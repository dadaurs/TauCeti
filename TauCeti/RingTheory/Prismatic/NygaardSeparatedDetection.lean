/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedDetection
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeLift

/-!
# Faithfulness on maps with separated target

For detection in Bhatt–Scholze, Proposition 12.8 (4), faithful flatness
on the ordinary power quotients detects vanishing of maps into adically
separated modules after derived completed base change and passage to H⁰.
This uses the adjunction with targets killed by a power. No claim of
faithfulness on all derived morphisms is needed.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory Ideal TensorProduct

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {I : Ideal A} {J : Ideal B} (hJ : J.FG) (f : A →+* B)
  {M N : ModuleCat.{u} A} (g : M ⟶ N)

local notation "T" => derivedCompletedBaseChange J hJ f
local notation "G" => transportH0 T
local notation "R" => ModuleCat.restrictScalars f

/-- If completed transport kills a map on H⁰, then every test map to a
derived complete target annihilates it. -/
theorem comp_eq_zero_of_completed_map_eq_zero (hg : (G).map g = 0)
    {Y : ModuleCat.{u} B} (hy : IsDerivedComplete J Y) (v : N ⟶ (R).obj Y) :
    g ≫ v = 0 := by
  have : ((T).obj ((singleFunctor (ModuleCat A) 0).obj M)).IsLE 0 := isLE_transport T M
  have h : derivedCompletedLift f hJ hy (g ≫ v) = 0 := by
    rw [← derivedCompletedLift_pre]
    apply (homAddEquivOfIsLE Y).injective
    rw [homAddEquivOfIsLE_apply, Functor.map_comp]
    change ((G).map g ≫ _) ≫ _ = _
    rw [hg, zero_comp, zero_comp, map_zero]
  have he := derivedCompletedHomEquiv_lift f hJ hy (g ≫ v)
  rw [h, derivedCompletedHomEquiv_apply, Adjunction.homEquiv_unit] at he
  apply (singleFunctor _ 0).map_injective
  apply (cancel_mono (((R).mapDerivedCategorySingleFunctor 0).inv.app Y)).mp
  simpa using he.symm

section Power

variable (n : ℕ) [Algebra (A ⧸ I ^ n) (B ⧸ J ^ n)]
  [Module.FaithfullyFlat (A ⧸ I ^ n) (B ⧸ J ^ n)]
  (hsq : (algebraMap (A ⧸ I ^ n) (B ⧸ J ^ n)).comp (Ideal.Quotient.mk (I ^ n)) =
    (Ideal.Quotient.mk (J ^ n)).comp f)

include hsq in
/-- The vanishing map takes values in the indicated ideal power. -/
theorem mem_pow_of_completed_map_eq_zero (hg : (G).map g = 0) (x : M) :
    g x ∈ I ^ n • (⊤ : Submodule A N) := by
  let K := I ^ n • (⊤ : Submodule A N)
  let V := (B ⧸ J ^ n) ⊗[A ⧸ I ^ n] (N ⧸ K)
  let Y := (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ n))).obj
    (ModuleCat.of (B ⧸ J ^ n) V)
  have hy : IsDerivedComplete J Y := by
    apply IsDerivedComplete.of_pow_smul_eq_bot (k := n)
    rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
    refine fun a ha ↦ Module.mem_annihilator.mpr fun z ↦ ?_
    change Ideal.Quotient.mk (J ^ n) a • (show V from z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  let j := TensorProduct.mk (A ⧸ I ^ n) (B ⧸ J ^ n) (N ⧸ K) 1
  have he (a : A) (y : N) : j (K.mkQ (a • y)) =
      Ideal.Quotient.mk (J ^ n) (f a) • j (K.mkQ y) := by
    rw [map_smul, ← IsScalarTower.algebraMap_smul (A ⧸ I ^ n) a, map_smul,
      ← IsScalarTower.algebraMap_smul (B ⧸ J ^ n)]
    exact congrArg (· • j (K.mkQ y)) (RingHom.congr_fun hsq a)
  let v : N ⟶ (R).obj Y := ModuleCat.ofHom (X := N) (Y := (R).obj Y)
    { toFun := fun y ↦ j (K.mkQ y)
      map_add' := fun y z ↦ (congrArg j (map_add K.mkQ y z)).trans (map_add j _ _)
      map_smul' := he }
  have h := comp_eq_zero_of_completed_map_eq_zero hJ f g hg hy v
  have hz : j (K.mkQ (g x)) = 0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  rw [← map_zero j] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (Module.FaithfullyFlat.tensorProduct_mk_injective (B := B ⧸ J ^ n) (N ⧸ K) hz)

end Power

variable [∀ m : ℕ, Algebra (A ⧸ I ^ m) (B ⧸ J ^ m)]
  [∀ m : ℕ, Module.FaithfullyFlat (A ⧸ I ^ m) (B ⧸ J ^ m)]
  (hs : ∀ m : ℕ, (algebraMap (A ⧸ I ^ m) (B ⧸ J ^ m)).comp (Ideal.Quotient.mk (I ^ m)) =
    (Ideal.Quotient.mk (J ^ m)).comp f)

include hs in
/-- Faithfulness of H⁰ of completed extension on maps into separated modules. -/
theorem eq_zero_of_completed_map_eq_zero (hN : IsHausdorff I N) (hg : (G).map g = 0) :
    g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply hN.haus
  intro n
  rw [SModEq.zero]
  exact mem_pow_of_completed_map_eq_zero hJ f g n (hs n) hg x

include hs in
/-- Reflect containment in a submodule with separated quotient. This is
the direction needed to descend a graded Frobenius image bound. -/
theorem range_le_of_completed_range_le (C : Submodule A N)
    (hN : IsHausdorff I (N ⧸ C))
    (hg : ((G).map g).hom.range ≤ ((G).map (ModuleCat.ofHom C.subtype)).hom.range) :
    g.hom.range ≤ C := by
  have he : g ≫ ModuleCat.ofHom C.mkQ = 0 := by
    refine eq_zero_of_completed_map_eq_zero hJ f _ hs hN ?_
    rw [Functor.map_comp]
    have hz : ModuleCat.ofHom C.subtype ≫ ModuleCat.ofHom C.mkQ = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero _).mpr x.property
    have he' := congrArg (G).map hz
    rw [Functor.map_comp, Functor.map_zero] at he'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := hg (show (G).map g x ∈ ((G).map g).hom.range from ⟨x, rfl⟩)
    change (G).map (ModuleCat.ofHom C.mkQ) (((G).map g).hom x) = 0
    rw [← hy]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he') y
  rintro _ ⟨x, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x)

end TauCeti.Prismatic.Nygaard
