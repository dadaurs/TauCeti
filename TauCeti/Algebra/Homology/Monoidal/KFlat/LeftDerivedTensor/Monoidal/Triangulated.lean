/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Triangulated

/-!
# The derived category as a tensor triangulated category

Let `C` be an abelian braided monoidal category such that the K-flat complexes form a left
derivability structure. The derived category of `C` has the monoidal structure of
`TauCeti/Algebra/Homology/Monoidal/KFlat/LeftDerivedTensor/Monoidal/Basic.lean`, given by the
derived tensor product. This file states that it is compatible with the triangulated structure.

* The tensor product commutes with shifts in each variable. The isomorphisms are
  `TauCeti.derivedTensorShift₁Iso` and `TauCeti.derivedTensorShift₂Iso`. If both variables are
  shifted, by `m` and by `n`, then the two ways to compare `X⟦m⟧ ⊗ Y⟦n⟧` with a shift of `X ⊗ Y`
  differ by the sign `(-1) ^ (m * n)`. These are the laws of Mathlib's
  `CategoryTheory.Functor.CommShift₂Int`.
* The functors `X ⊗ -` and `- ⊗ X` are triangulated.
* The braiding `X ⊗ Y ≅ Y ⊗ X` commutes with shifts of `Y`.

The tensor product of `DerivedCategory C` is the bifunctor `TauCeti.derivedTensor C` by definition,
and its braiding is `TauCeti.derivedTensorBraiding C`. So the statements are those of
`TauCeti/Algebra/Homology/Monoidal/KFlat/LeftDerivedTensor/Shift.lean` and
`TauCeti/Algebra/Homology/Monoidal/KFlat/LeftDerivedTensor/Triangulated.lean` for this bifunctor.

## Main declarations

* `DerivedCategory.instCommShift₂IntCurriedTensor`: the compatibility with shifts. Its isomorphisms
  are given by `DerivedCategory.commShiftIso_tensorLeft` and
  `DerivedCategory.commShiftIso_tensorRight`.
* The instances `(tensorLeft X).IsTriangulated` and `(tensorRight X).IsTriangulated` for an object
  `X` of `DerivedCategory C`.
* The instance `NatTrans.CommShift` for the braiding `X ⊗ - ⟶ - ⊗ X` of an object `X` of
  `DerivedCategory C`.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor
open scoped MonoidalCategory

universe w

namespace DerivedCategory

open TauCeti Pretriangulated

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

/-- The tensor product of the derived category commutes with shifts in each variable. The two ways
to shift both variables, by `m` and by `n`, differ by the sign `(-1) ^ (m * n)`. -/
instance instCommShift₂IntCurriedTensor :
    (MonoidalCategory.curriedTensor (DerivedCategory C)).CommShift₂Int :=
  inferInstanceAs (derivedTensor C).CommShift₂Int

/-- The isomorphism `X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧` is `TauCeti.derivedTensorShift₂Iso`. -/
lemma commShiftIso_tensorLeft (X Y : DerivedCategory C) (n : ℤ) :
    ((MonoidalCategory.tensorLeft X).commShiftIso n).app Y =
      ((derivedTensorShift₂Iso C n).app X).app Y :=
  congr($(commShiftIso_derivedTensor_obj X n).app Y)

/-- The isomorphism `X⟦n⟧ ⊗ Y ≅ (X ⊗ Y)⟦n⟧` is `TauCeti.derivedTensorShift₁Iso`. -/
lemma commShiftIso_tensorRight (X Y : DerivedCategory C) (n : ℤ) :
    ((MonoidalCategory.tensorRight Y).commShiftIso n).app X =
      ((derivedTensorShift₁Iso C n).app X).app Y :=
  congr($(commShiftIso_derivedTensor_flip_obj Y n).app X)

/-- The braiding `X ⊗ Y ≅ Y ⊗ X` commutes with shifts of `Y`. -/
instance (X : DerivedCategory C) :
    NatTrans.CommShift
      ((BraidedCategory.curriedBraidingNatIso (DerivedCategory C)).hom.app X) ℤ := by
  rw [curriedBraidingNatIso_eq]
  exact derivedTensorBraiding_commShift X

/-- The functor `X ⊗ -` on the derived category is triangulated. -/
instance (X : DerivedCategory C) : (MonoidalCategory.tensorLeft X).IsTriangulated :=
  derivedTensor_obj_isTriangulated X

/-- The functor `- ⊗ X` on the derived category is triangulated. -/
instance (X : DerivedCategory C) : (MonoidalCategory.tensorRight X).IsTriangulated :=
  derivedTensor_flip_obj_isTriangulated X

end DerivedCategory
