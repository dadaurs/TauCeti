/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Retract

import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Tensor products of powers of the unit

Let `C` be a monoidal category and write `𝟙^I` for the product of copies of the tensor unit indexed
by a type `I`. The projections induce a natural comparison map `𝟙^I ⊗ 𝟙^J ⟶ 𝟙^(I × J)`
(`CategoryTheory.MonoidalCategory.unitPowerTensor`), whose coordinate at `(i, j)` is the tensor
product of the projections `π i` and `π j`. In general it is not an isomorphism.

In a preadditive monoidal category an injection `I ↪ I'` makes `𝟙^I` a retract of `𝟙^I'`
(`CategoryTheory.MonoidalCategory.unitPowerRetract`), by extension by zero and restriction. These
retractions are compatible with the comparison maps, so the comparison for `I` and `J` is an
isomorphism as soon as the one for `I'` and `J'` is
(`CategoryTheory.MonoidalCategory.isIso_unitPowerTensor_of_injective`).
-/

public section

namespace CategoryTheory.MonoidalCategory

open Limits

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- The product of copies of the tensor unit indexed by `I`. -/
noncomputable abbrev unitPower (I : Type*) [HasProductsOfShape I C] : C := ∏ᶜ fun _ : I ↦ 𝟙_ C

section

variable (I J : Type*) [HasProductsOfShape I C] [HasProductsOfShape J C]
  [HasProductsOfShape (I × J) C]

/-- The comparison map `𝟙^I ⊗ 𝟙^J ⟶ 𝟙^(I × J)` induced by the projections. -/
noncomputable def unitPowerTensor : unitPower C I ⊗ unitPower C J ⟶ unitPower C (I × J) :=
  Pi.lift fun p ↦ (Pi.π _ p.1 ⊗ₘ Pi.π _ p.2) ≫ (λ_ (𝟙_ C)).hom

variable {I J}

/-- The coordinate at `(i, j)` of the comparison is the tensor product of the projections. -/
@[reassoc (attr := simp)]
lemma unitPowerTensor_comp_π (p : I × J) :
    unitPowerTensor C I J ≫ Pi.π _ p =
      (Pi.π (fun _ : I ↦ 𝟙_ C) p.1 ⊗ₘ Pi.π (fun _ : J ↦ 𝟙_ C) p.2) ≫ (λ_ (𝟙_ C)).hom :=
  Pi.lift_comp_π _ _

end

section Retract

variable [HasZeroMorphisms C]

open Classical in
/-- An injection `I ↪ I'` makes the power `𝟙^I` a retract of `𝟙^I'`: the section is extension by
zero and the retraction is restriction. -/
noncomputable def unitPowerRetract {I I' : Type*} [HasProductsOfShape I C]
    [HasProductsOfShape I' C] {f : I → I'} (hf : Function.Injective f) :
    Retract (unitPower C I) (unitPower C I') where
  i := Pi.lift fun k ↦ if h : ∃ i, f i = k then Pi.π _ h.choose else 0
  r := Pi.lift fun i ↦ Pi.π _ (f i)
  retract := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    have h : ∃ j, f j = f i := ⟨i, rfl⟩
    simp [hf h.choose_spec]

variable {I I' : Type*} [HasProductsOfShape I C] [HasProductsOfShape I' C] {f : I → I'}
  (hf : Function.Injective f)

/-- The retraction is restriction along the injection. -/
@[reassoc (attr := simp)]
lemma unitPowerRetract_r_comp_π (i : I) :
    (unitPowerRetract C hf).r ≫ Pi.π _ i = Pi.π (fun _ : I' ↦ 𝟙_ C) (f i) :=
  Pi.lift_comp_π _ _

/-- The section is the identity on the coordinates in the image of the injection. -/
@[reassoc (attr := simp)]
lemma unitPowerRetract_i_comp_π_apply (i : I) :
    (unitPowerRetract C hf).i ≫ Pi.π _ (f i) = Pi.π (fun _ : I ↦ 𝟙_ C) i := by
  have h : ∃ j, f j = f i := ⟨i, rfl⟩
  simp [unitPowerRetract, hf h.choose_spec]

/-- The section vanishes on the coordinates outside the image of the injection. -/
@[reassoc]
lemma unitPowerRetract_i_comp_π_of_notMem {k : I'} (hk : k ∉ Set.range f) :
    (unitPowerRetract C hf).i ≫ Pi.π (fun _ : I' ↦ 𝟙_ C) k = 0 := by
  have h : ¬ ∃ j, f j = k := hk
  simp [unitPowerRetract, h]

end Retract

/-- If the comparison `𝟙^I' ⊗ 𝟙^J' ⟶ 𝟙^(I' × J')` is an isomorphism, then so is the comparison
for `I` and `J` whenever `I` injects into `I'` and `J` injects into `J'`. -/
theorem isIso_unitPowerTensor_of_injective [Preadditive C] [MonoidalPreadditive C]
    {I I' J J' : Type*} [HasProductsOfShape I C] [HasProductsOfShape I' C]
    [HasProductsOfShape J C] [HasProductsOfShape J' C] [HasProductsOfShape (I × J) C]
    [HasProductsOfShape (I' × J') C] {f : I → I'} {g : J → J'} (hf : Function.Injective f)
    (hg : Function.Injective g) [IsIso (unitPowerTensor C I' J')] :
    IsIso (unitPowerTensor C I J) := by
  let r₁ := unitPowerRetract C hf
  let r₂ := unitPowerRetract C hg
  let r₃ := unitPowerRetract C (hf.prodMap hg)
  have hi : (r₁.i ⊗ₘ r₂.i) ≫ unitPowerTensor C I' J' = unitPowerTensor C I J ≫ r₃.i := by
    refine Pi.hom_ext _ _ fun ⟨a, b⟩ ↦ ?_
    simp only [Category.assoc, unitPowerTensor_comp_π, tensorHom_comp_tensorHom_assoc]
    by_cases ha : a ∈ Set.range f
    · by_cases hb : b ∈ Set.range g
      · obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ := hb
        have h := unitPowerRetract_i_comp_π_apply C (hf.prodMap hg) (i, j)
        rw [Prod.map_apply] at h
        simp [r₁, r₂, r₃, h]
      · have h : (a, b) ∉ Set.range (Prod.map f g) := by
          rintro ⟨⟨i, j⟩, h⟩
          exact hb ⟨j, (Prod.mk.inj h).2⟩
        simp [r₂, r₃, unitPowerRetract_i_comp_π_of_notMem C hg hb,
          unitPowerRetract_i_comp_π_of_notMem C (hf.prodMap hg) h]
    · have h : (a, b) ∉ Set.range (Prod.map f g) := by
        rintro ⟨⟨i, j⟩, h⟩
        exact ha ⟨i, (Prod.mk.inj h).1⟩
      simp [r₁, r₃, unitPowerRetract_i_comp_π_of_notMem C hf ha,
        unitPowerRetract_i_comp_π_of_notMem C (hf.prodMap hg) h]
  have hr : (r₁.r ⊗ₘ r₂.r) ≫ unitPowerTensor C I J = unitPowerTensor C I' J' ≫ r₃.r := by
    refine Pi.hom_ext _ _ fun ⟨i, j⟩ ↦ ?_
    simp [r₁, r₂, r₃, tensorHom_comp_tensorHom_assoc]
  exact (MorphismProperty.isomorphisms C).of_retract
    { i := Arrow.homMk (r₁.i ⊗ₘ r₂.i) r₃.i hi
      r := Arrow.homMk (r₁.r ⊗ₘ r₂.r) r₃.r hr
      retract := Arrow.hom_ext _ _ ((tensorHom_comp_tensorHom _ _ _ _).trans (by
        rw [r₁.retract, r₂.retract, id_tensorHom_id]; rfl)) r₃.retract }
    (MorphismProperty.isomorphisms.infer_property (unitPowerTensor C I' J'))

end CategoryTheory.MonoidalCategory
