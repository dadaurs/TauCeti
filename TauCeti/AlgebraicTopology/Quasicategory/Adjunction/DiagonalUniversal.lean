/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
public import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion

/-!
# Coproducts and the forgetful functor of an undercategory

Let `E` be a quasicategory. A coproduct `A ⟶ R ⟵ B` in `E` is a universal arrow
`(A, B) ⟶ (R, R)` to the diagonal functor of `E`. We show that in this case `B ⟶ R` is a universal
arrow to the forgetful functor of the undercategory `E_{A/}`, where `R` is an object under `A` by
the other map.

## Main results

* `SSet.comma.isInitialVertex_of_diagonal`
* `SSet.comma.isUniversalArrow_π_of_diagonal`
* `SSet.comma.exists_adjunction_π_of_diagonal`

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and §4.4.1.
-/

public section

universe u

open SSet.HomotopyCategory CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

/-- The diagonal functor. -/
abbrev SSet.diagonal (E : SSet.{u}) : E ⟶ E ⊗ E := lift (𝟙 E) (𝟙 E)

namespace SSet.comma

variable {E : SSet.{u}} (A B : E _⦋0⦌)

/-- A cospan `A ⟶ R ⟵ B` as an arrow from `(A, B)` to the diagonal. -/
private noncomputable def toDiagonal : comma (π (𝟙 E) A) B ⟶
    comma (diagonal E) ((A, B) : (E ⊗ E : SSet.{u}) _⦋0⦌) :=
  lift (π _ _ ≫ π _ _) (CartesianMonoidalCategory.lift
    (join.map (𝟙 _) (π _ _) ≫ coneMap (𝟙 E) A) (coneMap _ _))
    (by
      rw [comp_lift, join.inl_map_assoc, Category.id_comp, inl_coneMap, inl_coneMap]
      rfl)
    (by
      rw [comp_lift, join.inr_map_assoc, inr_coneMap, inr_coneMap, comp_lift, Category.assoc,
        Category.comp_id])

private noncomputable def ofDiagonal :
    comma (diagonal E) ((A, B) : (E ⊗ E : SSet.{u}) _⦋0⦌) ⟶ comma (π (𝟙 E) A) B :=
  lift (lift (π _ _) (coneMap _ _ ≫ fst _ _)
      (by rw [reassoc_of% inl_coneMap]; rfl)
      (by rw [reassoc_of% inr_coneMap, lift_fst]))
    (coneMap _ _ ≫ snd _ _)
    (by rw [reassoc_of% inl_coneMap]; rfl)
    (by rw [reassoc_of% inr_coneMap, lift_snd, lift_π, Category.comp_id])

private lemma map_id_comp {X Y Z W : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : join Δ[0] Z ⟶ W) :
    join.map (𝟙 Δ[0]) (f ≫ g) ≫ h = join.map (𝟙 _) f ≫ join.map (𝟙 _) g ≫ h := by
  rw [← join.map_comp_assoc, Category.id_comp]

private lemma toDiagonal_ofDiagonal : toDiagonal A B ≫ ofDiagonal A B = 𝟙 _ := by
  refine hom_ext (hom_ext ?_ ?_) ?_
  · simp [toDiagonal, ofDiagonal]
  · simp only [Category.assoc, ofDiagonal, lift_π, Category.id_comp, map_id_comp,
      map_lift_coneMap]
    rw [toDiagonal, ← Category.assoc, map_lift_coneMap, lift_fst]
  · simp only [ofDiagonal, map_id_comp, map_lift_coneMap]
    rw [toDiagonal, ← Category.assoc, map_lift_coneMap, lift_snd, join.map_id, Category.id_comp]

variable {A B}

private lemma leg_toDiagonal_edge (x : (comma (π (𝟙 E) A) B) _⦋0⦌) :
    (leg ((toDiagonal A B).app _ x)).edge = ((leg ((π _ _).app _ x)).edge, (leg x).edge) := by
  have h : yonedaEquiv.symm ((toDiagonal A B).app _ x) = yonedaEquiv.symm x ≫ toDiagonal A B :=
    (yonedaEquiv_symm_comp _ _).symm
  have h' : yonedaEquiv.symm ((π _ _).app _ x) = yonedaEquiv.symm x ≫ π (π (𝟙 E) A) B :=
    (yonedaEquiv_symm_comp _ _).symm
  rw [leg_edge, h, map_id_comp, toDiagonal, map_lift_coneMap, leg_edge, h', map_id_comp, leg_edge]
  rfl

variable [E.Quasicategory]

/-- Let `(A, B) ⟶ (R, R)` be a universal arrow to the diagonal, given by a vertex of an iterated
undercategory. Then this vertex is initial. -/
theorem isInitialVertex_of_diagonal {L : (⟨E ⊗ E, inferInstance⟩ : QCat.{u}) ⟶ ⟨E, inferInstance⟩}
    (adj : Bicategory.Adjunction L (ObjectProperty.homMk (diagonal E)))
    (x : (comma (π (𝟙 E) A) B) _⦋0⦌) {R : E _⦋0⦌}
    (η : Edge ((A, B) : (E ⊗ E : SSet.{u}) _⦋0⦌) ((diagonal E).app _ R))
    (hη : IsUniversalArrow (diagonal E) η)
    (h₁ : (leg ((π _ _).app _ x)).edge = η.edge.1) (h₂ : (leg x).edge = η.edge.2) :
    (comma (π (𝟙 E) A) B).IsInitialVertex x := by
  refine .of_retract _ _ (toDiagonal_ofDiagonal A B) ?_
  refine adj.isInitialVertex_comma_of_isUniversalArrow ?_
  have he : (leg ((toDiagonal A B).app _ x)).edge = η.edge := by
    rw [leg_toDiagonal_edge, h₁, h₂]
    rfl
  obtain rfl : R = (π (diagonal E) _).app _ ((toDiagonal A B).app _ x) := by
    have h := η.tgt_eq.symm.trans ((congrArg _ he.symm).trans (Edge.tgt_eq _))
    exact congrArg Prod.fst h
  obtain rfl : leg ((toDiagonal A B).app _ x) = η := Edge.ext he
  exact hη

/-- **Coproducts and undercategories.** If `(A, B) ⟶ (R, R)` is a universal arrow to the diagonal,
then `B ⟶ R` is a universal arrow to the forgetful functor of the undercategory of `A`. -/
theorem isUniversalArrow_π_of_diagonal
    {L : (⟨E ⊗ E, inferInstance⟩ : QCat.{u}) ⟶ ⟨E, inferInstance⟩}
    (adj : Bicategory.Adjunction L (ObjectProperty.homMk (diagonal E)))
    {r : (comma (𝟙 E) A) _⦋0⦌} (g : Edge B ((π (𝟙 E) A).app _ r)) {R : E _⦋0⦌}
    (η : Edge ((A, B) : (E ⊗ E : SSet.{u}) _⦋0⦌) ((diagonal E).app _ R))
    (hη : IsUniversalArrow (diagonal E) η)
    (h₁ : (leg r).edge = η.edge.1) (h₂ : g.edge = η.edge.2) :
    IsUniversalArrow (π (𝟙 E) A) g := by
  obtain ⟨x, rfl, hx⟩ := exists_leg_edge_eq (i := π (𝟙 E) A) r g
  obtain rfl : leg x = g := Edge.ext hx
  exact isUniversalArrow_of_isInitialVertex (isInitialVertex_of_diagonal adj x η hη h₁ h₂)

/-- If the diagonal of `E` has a left adjoint, then so does the forgetful functor of the
undercategory of an object. -/
theorem exists_adjunction_π_of_diagonal
    {L : (⟨E ⊗ E, inferInstance⟩ : QCat.{u}) ⟶ ⟨E, inferInstance⟩}
    (adj : Bicategory.Adjunction L (ObjectProperty.homMk (diagonal E))) (A : E _⦋0⦌) :
    ∃ F : (⟨E, inferInstance⟩ : QCat.{u}) ⟶ ⟨comma (𝟙 E) A, inferInstance⟩,
      Nonempty (Bicategory.Adjunction F (ObjectProperty.homMk (π (𝟙 E) A))) := by
  refine QCat.exists_adjunction_of_forall_isInitialVertex _ fun B ↦ ?_
  obtain ⟨η, hη⟩ : ∃ η : Edge ((A, B) : (E ⊗ E : SSet.{u}) _⦋0⦌)
      ((diagonal E).app _ (L.hom.app _ (A, B))), homMk η =
        adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk (A, B)) := homMk_surjective _
  obtain ⟨r, hr, hr'⟩ := exists_leg_edge_eq (i := 𝟙 E) (b := A) _ (η.map (fst _ _))
  obtain ⟨x, hx, hx'⟩ := exists_leg_edge_eq (i := π (𝟙 E) A) (b := B) r
    (Edge.mk (η.map (snd _ _)).edge (η.map (snd _ _)).src_eq
      ((η.map (snd _ _)).tgt_eq.trans hr.symm))
  subst hx
  exact ⟨x, isInitialVertex_of_diagonal adj x η (adj.isUniversalArrow_unit hη.symm) hr' hx'⟩

end SSet.comma
