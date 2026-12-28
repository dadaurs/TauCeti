/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Basic

/-!
# Mapping spaces of a product

The mapping spaces of a product of simplicial sets are the products of the mapping spaces of the
factors: the projections induce an isomorphism
`Hom_{∏ᵢ X i}(a, b) ≅ ∏ᵢ Hom_{X i}(a i, b i)` (`SSet.mappingSpace.isIso_piLift_map_π`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Simplicial

universe v u

namespace SSet.mappingSpace

variable {X Y : SSet.{u}}

/-- The family of edges classified by the map to `Hom_Y(f x, f y)` induced by `f : X ⟶ Y`. -/
lemma uncurry_comp_map_ι {Z : SSet.{u}} {x y : X _⦋0⦌} (φ : Z ⟶ (X.mappingSpace x y : SSet.{u}))
    (f : X ⟶ Y) : uncurry ((φ ≫ map x y f) ≫ (Y.mappingSpace _ _).ι) =
      uncurry (φ ≫ (X.mappingSpace x y).ι) ≫ f := by
  rw [Category.assoc, map_ι, ← Category.assoc, uncurry_natural_right]

/-- The projections identify a mapping space of a product with the product of the mapping
spaces. -/
instance isIso_piLift_map_π {ι : Type v} {X : ι → SSet.{u}} [HasProductsOfShape ι SSet.{u}]
    (a b : (∏ᶜ X : SSet.{u}) _⦋0⦌) : IsIso (Pi.lift fun i ↦ map a b (Pi.π X i)) := by
  let P : SSet.{u} := ∏ᶜ fun i ↦ ((X i).mappingSpace ((Pi.π X i).app _ a) ((Pi.π X i).app _ b) :
    SSet.{u})
  let g : Δ[1] ⊗ P ⟶ ∏ᶜ X :=
    Pi.lift fun i ↦ uncurry (Pi.π _ i ≫ ((X i).mappingSpace _ _).ι)
  have hg (i : ι) : g ≫ Pi.π X i = uncurry (Pi.π _ i ≫ ((X i).mappingSpace _ _).ι) := by
    simp [g]
  have hl (i : ι) : (Pi.lift fun i ↦ map a b (Pi.π X i)) ≫ Pi.π _ i = map a b (Pi.π X i) := by
    simp
  let r : P ⟶ ((∏ᶜ X : SSet.{u}).mappingSpace a b : SSet.{u}) :=
    Subcomplex.lift (curry g) ((range_le_mappingSpace_iff _).2 (by
      rw [uncurry_curry]
      constructor <;> refine Pi.hom_ext _ _ fun i ↦ ?_
      · rw [Category.assoc, hg, whiskerRight_δ_one_uncurry_comp_ι, const_comp]
      · rw [Category.assoc, hg, whiskerRight_δ_zero_uncurry_comp_ι, const_comp]))
  have hr : uncurry (r ≫ ((∏ᶜ X : SSet.{u}).mappingSpace a b).ι) = g := by
    rw [Subcomplex.lift_ι, uncurry_curry]
  refine ⟨r, ?_, Pi.hom_ext _ _ fun i ↦ ?_⟩
  · rw [← cancel_mono ((∏ᶜ X : SSet.{u}).mappingSpace a b).ι]
    refine uncurry_injective (Pi.hom_ext _ _ fun i ↦ ?_)
    rw [Category.assoc, uncurry_natural_left, hr, Category.assoc, hg,
      ← uncurry_natural_left, ← Category.assoc, hl, map_ι, Category.id_comp,
      uncurry_natural_right]
  · rw [Category.assoc, hl, Category.id_comp, ← cancel_mono ((X i).mappingSpace _ _).ι]
    refine uncurry_injective ?_
    rw [uncurry_comp_map_ι, hr, hg]

end SSet.mappingSpace
