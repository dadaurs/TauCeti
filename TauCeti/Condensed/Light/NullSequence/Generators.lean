/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Discrete.Basic
public import TauCeti.Condensed.Light.NullSequence.Tensor

import Mathlib.Condensed.Discrete.Module
import TauCeti.Condensed.Light.Basic
import TauCeti.CategoryTheory.Sites.Monoidal

/-!
# Generators and coordinates of the null-sequence module

Let `N = nullSeq R` be the null-sequence module, with finite generators `e₀, e₁, …`. We record the
generators as maps `TauCeti.nullSeqGenerator R n : 𝟙_ ⟶ N` out of the tensor unit, and the dual
coordinates `TauCeti.nullSeqCoord R n : N ⟶ 𝟙_`, characterized by `e_k ↦ 1` for `k = n` and
`e_k ↦ 0` for `k ≠ n` (`TauCeti.nullSeqGenerator_comp_nullSeqCoord`). A map from `N` to the unit, or
to a discrete module, is determined by its values on the generators
(`TauCeti.nullSeq_hom_ext_unit`).

The isomorphism `N ⊗ N ≅ N` sends `e_n ⊗ e_m` to the generator indexed by `Nat.pair n m`
(`TauCeti.tensorHom_nullSeqGenerator_comp_nullSeqTensorIso_hom`), hence it identifies the
coordinate `Nat.pair n m` with the tensor product of the coordinates `n` and `m`
(`TauCeti.nullSeqTensorIso_hom_comp_nullSeqCoord`).
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory LightCondensed Opposite LightProfinite

namespace TauCeti

variable (R : Type u) [CommRing R]

local notation "F" => lightProfiniteToLightCondSet ⋙ free R
local notation "C" => liftedSequence
local notation "q₀" => NatTrans.app (toReducedLightFree R) (Under.mk inftyPoint)
local notation "D" => LightCondMod.LocallyConstant.functor R

/-- The inclusion of the point `n` in the convergent sequence. -/
private noncomputable def pointInclusion (n : ℕ) : 𝟙_ LightProfinite.{u} ⟶ liftedSequence :=
  CompHausLike.const _ (sequencePoint n)

/-- The finite generator `e_n` of the null-sequence module, as a map out of the tensor unit. -/
noncomputable def nullSeqGenerator (n : ℕ) : 𝟙_ (LightCondMod R) ⟶ nullSeq R :=
  Functor.LaxMonoidal.ε F ≫ (F).map (pointInclusion n) ≫ q₀

/-- The isomorphism `nullSeqTensorIso` sends the tensor product of the generators `e_n` and `e_m` to
the generator indexed by `Nat.pair n m`. -/
@[reassoc]
lemma tensorHom_nullSeqGenerator_comp_nullSeqTensorIso_hom (n m : ℕ) :
    (nullSeqGenerator R n ⊗ₘ nullSeqGenerator R m) ≫ (nullSeqTensorIso R).hom =
      (λ_ (𝟙_ (LightCondMod R))).hom ≫ nullSeqGenerator R (Nat.pair n m) := by
  have hp : (pointInclusion n ⊗ₘ pointInclusion m) ≫ sequenceSmash =
      (λ_ _).hom ≫ pointInclusion.{u} (Nat.pair n m) := by
    apply ConcreteCategory.hom_ext
    intro p
    induction p using LightProfinite.prodMk_induction with | h _ _
    exact sequenceSmash_point_point n m
  have hε : (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) ≫ Functor.LaxMonoidal.μ F _ _ ≫
      (F).map (λ_ (𝟙_ LightProfinite.{u})).hom =
        (λ_ (𝟙_ (LightCondMod R))).hom ≫ Functor.LaxMonoidal.ε F := by
    rw [tensorHom_def', assoc, ← Functor.LaxMonoidal.left_unitality,
      leftUnitor_naturality]
  simp only [nullSeqGenerator]
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, assoc, assoc,
    tensorHom_toReducedLightFree_comp_nullSeqTensorIso_hom,
    Functor.LaxMonoidal.μ_natural_assoc, ← (F).map_comp_assoc, hp, (F).map_comp, assoc]
  simpa only [assoc] using hε =≫ ((F).map (pointInclusion (Nat.pair n m)) ≫ q₀)

section Discrete

variable {R}

/-- Maps from the tensor unit to a discrete module are elements of the module. -/
private noncomputable def unitHomEquiv (M : ModuleCat.{u} R) :
    (𝟙_ (LightCondMod R) ⟶ (D).obj M) ≃+ M :=
  let a : (𝟙_ (LightCondMod R) ⟶ (D).obj M) ≃+ ((F).obj (𝟙_ LightProfinite.{u}) ⟶ (D).obj M) :=
    { toFun g := Functor.OplaxMonoidal.η F ≫ g
      invFun g := Functor.LaxMonoidal.ε F ≫ g
      left_inv _ := Functor.Monoidal.ε_η_assoc _ _
      right_inv _ := Functor.Monoidal.η_ε_assoc _ _
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _ }
  let b : LocallyConstant (𝟙_ LightProfinite.{u} : LightProfinite.{u}) M ≃+ M :=
    { toFun f := f (PUnit.unit : PUnit.{u + 1})
      invFun x := .const _ x
      left_inv _ := LocallyConstant.ext fun _ ↦ rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  a.trans ((𝟙_ LightProfinite.{u}).freeModuleHomEquiv.trans
    ((M.lightLocallyConstantSectionsEquiv (𝟙_ LightProfinite.{u})).toAddEquiv.trans b))

private lemma unitHomEquiv_apply (M : ModuleCat.{u} R) (g : 𝟙_ (LightCondMod R) ⟶ (D).obj M) :
    unitHomEquiv M g = M.lightLocallyConstantSectionsEquiv (𝟙_ LightProfinite.{u})
      ((𝟙_ LightProfinite.{u}).freeModuleHomEquiv (Functor.OplaxMonoidal.η F ≫ g))
        (PUnit.unit : PUnit.{u + 1}) := (rfl)

private lemma unitHomEquiv_map {M N : ModuleCat.{u} R} (g : 𝟙_ (LightCondMod R) ⟶ (D).obj M)
    (f : M ⟶ N) : unitHomEquiv N (g ≫ (D).map f) = f (unitHomEquiv M g) := by
  rw [unitHomEquiv_apply, ← assoc, freeModuleHomEquiv_postcomp,
    ModuleCat.lightLocallyConstantSectionsEquiv_map_app_apply, unitHomEquiv_apply]

/-- The value on `e_n` of a map from the null-sequence module to a discrete module is its
coefficient at `n`. -/
private lemma unitHomEquiv_nullSeqGenerator_comp (M : ModuleCat.{u} R)
    (f : nullSeq R ⟶ (D).obj M) (n : ℕ) :
    unitHomEquiv M (nullSeqGenerator R n ≫ f) = M.nullSeqHomEquivFinsupp f n := by
  rw [unitHomEquiv_apply, nullSeqGenerator, assoc, assoc, Functor.Monoidal.η_ε_assoc,
    Functor.comp_map, freeModuleHomEquiv_comp,
    ModuleCat.lightLocallyConstantSectionsEquiv_map_apply, ModuleCat.nullSeqHomEquivFinsupp_apply,
    reducedLightFreeHomEquiv_apply_val]
  rfl

/-- Two maps from the null-sequence module to a discrete module agree if they agree on the
generators. -/
lemma nullSeq_hom_ext_locallyConstant {M : ModuleCat.{u} R} {f g : nullSeq R ⟶ (D).obj M}
    (h : ∀ n, nullSeqGenerator R n ≫ f = nullSeqGenerator R n ≫ g) : f = g := by
  refine M.nullSeqHomEquivFinsupp.injective (Finsupp.ext fun n ↦ ?_)
  rw [← unitHomEquiv_nullSeqGenerator_comp, h, unitHomEquiv_nullSeqGenerator_comp]

variable (R) in
/-- The tensor unit is discrete, with `1` corresponding to the identity. -/
private lemma exists_unitIso : ∃ e : 𝟙_ (LightCondMod R) ≅ (D).obj (ModuleCat.of R R),
    unitHomEquiv _ e.hom = 1 := by
  let e₀ : 𝟙_ (LightCondMod R) ≅ (D).obj (ModuleCat.of R R) :=
    Sheaf.tensorUnitIsoConstantSheaf (coherentTopology LightProfinite.{u}) (ModuleCat R) ≪≫
      ((LightCondMod.LocallyConstant.functorIsoDiscrete R).app _).symm
  -- Rescale `e₀` by the inverse of the element that it represents.
  let o := (unitHomEquiv (ModuleCat.of R R)).symm 1
  obtain ⟨r, hr⟩ := (D).map_surjective (e₀.inv ≫ o)
  have ho : e₀.hom ≫ (D).map r = o := by rw [hr, e₀.hom_inv_id_assoc]
  have h₁ : r (unitHomEquiv _ e₀.hom) = (1 : R) := by
    rw [← unitHomEquiv_map, ho]
    exact AddEquiv.apply_symm_apply _ _
  have hr₁ (x : R) : r x = x * r (1 : R) := by
    simpa using r.hom.map_smul x (1 : R)
  have hu : (unitHomEquiv _ e₀.hom : R) * r (1 : R) = 1 := by rw [← hr₁, h₁]
  have : IsIso r := (ConcreteCategory.isIso_iff_bijective r).2
    ⟨fun x y h ↦ (IsUnit.of_mul_eq_one_right _ hu).mul_left_injective
      (((hr₁ x).symm.trans h).trans (hr₁ y)), fun x ↦ ⟨x * unitHomEquiv _ e₀.hom, by
        rw [hr₁, mul_assoc, hu, mul_one]⟩⟩
  exact ⟨e₀ ≪≫ asIso ((D).map r), (congrArg _ ho).trans (AddEquiv.apply_symm_apply _ _)⟩

variable (R) in
/-- The tensor unit of light condensed modules is the discrete coefficient ring. -/
noncomputable def lightCondUnitIso : 𝟙_ (LightCondMod R) ≅ (D).obj (ModuleCat.of R R) :=
  (exists_unitIso R).choose

/-- Two maps from the null-sequence module to the tensor unit agree if they agree on the
generators. -/
lemma nullSeq_hom_ext_unit {f g : nullSeq R ⟶ 𝟙_ (LightCondMod R)}
    (h : ∀ n, nullSeqGenerator R n ≫ f = nullSeqGenerator R n ≫ g) : f = g := by
  rw [← cancel_mono (lightCondUnitIso R).hom]
  exact nullSeq_hom_ext_locallyConstant fun n ↦ by rw [reassoc_of% h n]

end Discrete

/-- The coordinate `n` of the null-sequence module: the map to the tensor unit that sends `e_n` to
`1` and the other generators to zero. -/
noncomputable def nullSeqCoord (n : ℕ) : nullSeq R ⟶ 𝟙_ (LightCondMod R) :=
  (ModuleCat.nullSeqHomEquivFinsupp (ModuleCat.of R R)).symm (Finsupp.single n (1 : R)) ≫
    (lightCondUnitIso R).inv

/-- After the identification of the tensor unit with the discrete coefficient ring, the coordinate
`n` is the indicator function of `n`. -/
@[reassoc (attr := simp)]
lemma nullSeqCoord_comp_lightCondUnitIso_hom (n : ℕ) :
    nullSeqCoord R n ≫ (lightCondUnitIso R).hom =
      (ModuleCat.nullSeqHomEquivFinsupp (ModuleCat.of R R)).symm (Finsupp.single n (1 : R)) := by
  simp [nullSeqCoord]

/-- The coordinates are dual to the generators. -/
@[reassoc]
lemma nullSeqGenerator_comp_nullSeqCoord (k n : ℕ) :
    nullSeqGenerator R k ≫ nullSeqCoord R n = if k = n then 𝟙 _ else 0 := by
  rw [← cancel_mono (lightCondUnitIso R).hom, assoc, nullSeqCoord_comp_lightCondUnitIso_hom]
  apply (unitHomEquiv _).injective
  rw [unitHomEquiv_nullSeqGenerator_comp, AddEquiv.apply_symm_apply]
  split_ifs with h
  · subst h
    rw [id_comp, Finsupp.single_eq_same]
    exact (exists_unitIso R).choose_spec.symm
  · simp [Ne.symm h]

/-- The isomorphism `N ⊗ N ≅ N` identifies the coordinate `Nat.pair n m` with the tensor product of
the coordinates `n` and `m`. -/
@[reassoc]
lemma nullSeqTensorIso_hom_comp_nullSeqCoord (n m : ℕ) :
    (nullSeqTensorIso R).hom ≫ nullSeqCoord R (Nat.pair n m) =
      (nullSeqCoord R n ⊗ₘ nullSeqCoord R m) ≫ (λ_ (𝟙_ (LightCondMod R))).hom := by
  rw [← cancel_epi (nullSeqTensorIso R).inv, Iso.inv_hom_id_assoc]
  refine nullSeq_hom_ext_unit fun k ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := Nat.pairEquiv.surjective k
  have h : nullSeqGenerator R (Nat.pair a b) ≫ (nullSeqTensorIso R).inv =
      (λ_ (𝟙_ (LightCondMod R))).inv ≫ (nullSeqGenerator R a ⊗ₘ nullSeqGenerator R b) := by
    rw [Iso.comp_inv_eq, assoc, tensorHom_nullSeqGenerator_comp_nullSeqTensorIso_hom,
      Iso.inv_hom_id_assoc]
  change nullSeqGenerator R (Nat.pair a b) ≫ _ = nullSeqGenerator R (Nat.pair a b) ≫ _
  rw [reassoc_of% h, tensorHom_comp_tensorHom_assoc, nullSeqGenerator_comp_nullSeqCoord,
    nullSeqGenerator_comp_nullSeqCoord, nullSeqGenerator_comp_nullSeqCoord]
  by_cases ha : a = n <;> by_cases hb : b = m <;> simp [ha, hb, Nat.pair_eq_pair]

end TauCeti
