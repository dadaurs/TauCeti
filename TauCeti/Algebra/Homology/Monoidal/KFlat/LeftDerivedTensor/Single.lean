/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle
public import TauCeti.CategoryTheory.Monoidal.UnitPower

/-!
# Derived tensor products of stalks

Let `C` be a braided abelian category in which the derived tensor product exists. For objects `M`
and `N` there is a canonical map from the derived tensor product of `M` in degree `i` and `N` in
degree `j` to the ordinary tensor product `M ⊗ N` in degree `i + j` (`TauCeti.derivedTensorSingle`),
natural in both variables (`TauCeti.derivedTensorSingle_naturality`). It is an isomorphism if `M` is
flat (`TauCeti.isIso_derivedTensorSingle_of_flat`).

For powers of the tensor unit, the projections give a map from the derived tensor product of `𝟙^I`
and `𝟙^J` to `𝟙^(I × J)` (`TauCeti.derivedTensorUnitPower`). It is an isomorphism if `𝟙^I` is flat
and the ordinary comparison `𝟙^I ⊗ 𝟙^J ⟶ 𝟙^(I × J)` is an isomorphism
(`TauCeti.isIso_derivedTensorUnitPower`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open CategoryTheory.MonoidalCategory (unitPower unitPowerTensor unitPowerTensor_comp_π)
open scoped MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory C]

/-- The canonical map from the derived tensor product of `M` in degree `i` and `N` in degree `j` to
`M ⊗ N` in degree `i + j`. -/
def derivedTensorSingle (M N : C) (i j : ℤ) :
    ((derivedTensor C).obj ((singleFunctor C i).obj M)).obj ((singleFunctor C j).obj N) ⟶
      (singleFunctor C (i + j)).obj (M ⊗ N) :=
  ((derivedTensorCounit C).app ((single C (.up ℤ) i).obj M)).app ((single C (.up ℤ) j).obj N) ≫
    (tensorSingleIso M N i j).hom

/-- The canonical map is the universal counit followed by the identification of the ordinary tensor
product of stalks. -/
lemma derivedTensorSingle_eq (M N : C) (i j : ℤ) :
    derivedTensorSingle M N i j =
      ((derivedTensorCounit C).app ((single C (.up ℤ) i).obj M)).app ((single C (.up ℤ) j).obj N) ≫
        (tensorSingleIso M N i j).hom :=
  (rfl)

/-- The canonical map from the derived to the ordinary tensor product of stalks is natural in both
variables. -/
@[reassoc]
lemma derivedTensorSingle_naturality {M M' N N' : C} (f : M ⟶ M') (g : N ⟶ N') (i j : ℤ) :
    ((derivedTensor C).map ((singleFunctor C i).map f)).app ((singleFunctor C j).obj N) ≫
        ((derivedTensor C).obj ((singleFunctor C i).obj M')).map ((singleFunctor C j).map g) ≫
          derivedTensorSingle M' N' i j =
      derivedTensorSingle M N i j ≫ (singleFunctor C (i + j)).map (f ⊗ₘ g) := by
  rw [derivedTensorSingle_eq, derivedTensorSingle_eq, Category.assoc,
    ← tensorSingleIso_hom_naturality]
  exact derivedTensorCounit_naturality_assoc ((single C (.up ℤ) i).map f)
    ((single C (.up ℤ) j).map g) _

/-- **Derived tensor products of flat stalks.** If `M` is flat, the derived tensor product of `M` in
degree `i` and `N` in degree `j` is `M ⊗ N` in degree `i + j`. -/
instance isIso_derivedTensorSingle_of_flat (M N : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft M)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft M)] (i j : ℤ) :
    IsIso (derivedTensorSingle M N i j) := by
  have := CochainComplex.isKFlat_single_of_flat M i
  have h := (CochainComplex.derivedTensorKFlatLeftIso ((single C (.up ℤ) i).obj M)
    ((single C (.up ℤ) j).obj N)).isIso_hom
  rw [CochainComplex.derivedTensorKFlatLeftIso_hom] at h
  exact IsIso.comp_isIso' h inferInstance

section UnitPower

variable (C) (I J : Type*) [HasProductsOfShape I C] [HasProductsOfShape J C]
  [HasProductsOfShape (I × J) C] (i j : ℤ)

/-- The map from the derived tensor product of `𝟙^I` in degree `i` and `𝟙^J` in degree `j` to
`𝟙^(I × J)` in degree `i + j` induced by the projections. -/
def derivedTensorUnitPower :
    ((derivedTensor C).obj ((singleFunctor C i).obj (unitPower C I))).obj
        ((singleFunctor C j).obj (unitPower C J)) ⟶
      (singleFunctor C (i + j)).obj (unitPower C (I × J)) :=
  derivedTensorSingle _ _ i j ≫ (singleFunctor C (i + j)).map (unitPowerTensor C I J)

variable {I J}

/-- The coordinate at `(a, b)` of `TauCeti.derivedTensorUnitPower` is the derived tensor product of
the projections `π a` and `π b`, followed by the canonical map for two copies of the unit. -/
@[reassoc]
lemma derivedTensorUnitPower_comp_π (a : I) (b : J) :
    derivedTensorUnitPower C I J i j ≫
        (singleFunctor C (i + j)).map (Pi.π (fun _ : I × J ↦ 𝟙_ C) (a, b)) =
      ((derivedTensor C).map ((singleFunctor C i).map (Pi.π _ a))).app _ ≫
        ((derivedTensor C).obj _).map ((singleFunctor C j).map (Pi.π _ b)) ≫
          derivedTensorSingle (𝟙_ C) (𝟙_ C) i j ≫
            (singleFunctor C (i + j)).map (λ_ (𝟙_ C)).hom := by
  rw [derivedTensorSingle_naturality_assoc, ← Functor.map_comp, derivedTensorUnitPower,
    Category.assoc, ← Functor.map_comp, unitPowerTensor_comp_π]

variable (I J)

/-- If `𝟙^I` is flat and the comparison `𝟙^I ⊗ 𝟙^J ⟶ 𝟙^(I × J)` is an isomorphism, then the derived
tensor product of `𝟙^I` and `𝟙^J` is `𝟙^(I × J)`. -/
theorem isIso_derivedTensorUnitPower
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft (unitPower C I))]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft (unitPower C I))]
    [IsIso (unitPowerTensor C I J)] : IsIso (derivedTensorUnitPower C I J i j) := by
  rw [derivedTensorUnitPower]
  infer_instance

end UnitPower

end TauCeti
