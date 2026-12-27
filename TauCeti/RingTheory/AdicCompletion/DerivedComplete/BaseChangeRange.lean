/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeDensity

/-!
# Images of completed extension maps

The H⁰ image is contained in a submodule with derived complete
quotient if and only if the original image is contained there.
Consequently the H⁰ image and the ordinary span agree after reduction
modulo each power of the ideal, with no flatness assumption.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

open scoped Pointwise

universe w w' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) {I : Ideal B} (hI : I.FG)
  {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B} (hY : IsDerivedComplete I Y)

local notation "R" => ModuleCat.restrictScalars f
local notation "T" => derivedCompletedBaseChange I hI f
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "H" => homologyFunctor (ModuleCat B) 0
local notation "U" => Functor.obj T (Functor.obj (singleFunctor _ 0) X)

variable (g : X ⟶ (ModuleCat.restrictScalars f).obj Y)

local notation "L" => completedLiftH0 f hI hY g
local notation "K" => Submodule.span B (Set.range (fun x ↦ @id Y (g x)))

theorem completedLiftH0_zero :
    completedLiftH0 f hI hY (0 : X ⟶ (R).obj Y) = 0 := by
  have he : derivedCompletedLift f hI hY (0 : X ⟶ (R).obj Y) = 0 := by
    apply (derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hY)).injective
    rw [derivedCompletedHomEquiv_lift, derivedCompletedHomEquiv_apply, Adjunction.homEquiv_unit]
    simp
  rw [completedLiftH0, he, Functor.map_zero, Limits.zero_comp]

/-- Test the image by any submodule with derived complete quotient. -/
theorem range_completedLiftH0_le_iff (P : Submodule B Y)
    (hP : IsDerivedComplete I (Y ⧸ P)) : (L).hom.range ≤ P ↔ K ≤ P := by
  refine ⟨fun h ↦ (span_le_range_completedLiftH0 f hI hY g).trans h, fun h ↦ ?_⟩
  have hg : g ≫ (R).map (ModuleCat.ofHom P.mkQ) = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero P).mpr (h (Submodule.subset_span ⟨x, rfl⟩))
  have he : L ≫ ModuleCat.ofHom P.mkQ = 0 := by
    rw [completedLiftH0_post f hI hY g (Z := ModuleCat.of B (Y ⧸ P)) hP, hg,
      completedLiftH0_zero]
  rintro _ ⟨x, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero P).mp (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom he) x)

/-- Equality of the two images modulo every power. -/
theorem range_completedLiftH0_sup_pow (n : ℕ) :
    (L).hom.range ⊔ I ^ n • (⊤ : Submodule B Y) = K ⊔ I ^ n • (⊤ : Submodule B Y) := by
  refine le_antisymm (sup_le ?_ le_sup_right)
    (sup_le_sup (span_le_range_completedLiftH0 f hI hY g) le_rfl)
  apply (range_completedLiftH0_le_iff f hI hY g _ ?_).mpr le_sup_left
  apply IsDerivedComplete.of_pow_smul_eq_bot (k := n)
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  intro b hb
  apply Module.mem_annihilator.mpr
  intro x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_sup_right (Submodule.smul_mem_smul hb Submodule.mem_top))

/-- When the image has separated quotient it is the ordinary adic closure
of the span of the original image. -/
theorem iInf_span_sup_pow_eq_range (hs : IsHausdorff I (Y ⧸ (L).hom.range)) :
    (⨅ n : ℕ, K ⊔ I ^ n • (⊤ : Submodule B Y)) = (L).hom.range := by
  simp_rw [← range_completedLiftH0_sup_pow f hI hY g]
  refine le_antisymm (fun x hx ↦ ?_) (le_iInf fun n ↦ le_sup_left)
  let P := (L).hom.range
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply hs.haus
  intro n
  rw [SModEq.zero]
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ((iInf_le _ n :
    (⨅ n : ℕ, P ⊔ I ^ n • (⊤ : Submodule B Y)) ≤ _) hx)
  change P.mkQ (y + z) ∈ _
  rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hy, zero_add]
  have h := Submodule.mem_map_of_mem (f := P.mkQ) hz
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr P.mkQ_surjective] at h
  exact h

end TauCeti
