/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Cartesianization.Basic
public import TauCeti.CategoryTheory.Cartesianization.Relation

/-!
# The maps of an exact diagram which belong to a class of morphisms

Let `G` be a diagram on the lattice of nonempty upper sets of a partially ordered set, and let `E`
be a class of morphisms. We consider the relation between upper sets `U ≤ V` that the map
`G U ⟶ G V` belongs to `E`. It is transitive if `E` is closed under composition, and stable
under base change if `E` is and `G` is exact.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.19.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type v} [Category.{w} C]

/-- The relation that the map between the values of a diagram belongs to a class of morphisms. -/
def mapRel (G : Shape P ⥤ C) (E : MorphismProperty C) (U V : Shape P) : Prop :=
  ∀ h : U ≤ V, E (G.map (homOfLE h))

variable {G : Shape P ⥤ C}

lemma mapRel_refl (G : Shape P ⥤ C) (E : MorphismProperty C) [E.ContainsIdentities]
    (U : Shape P) : mapRel G E U U := fun _ ↦ by
  change E (G.map (𝟙 U))
  rw [G.map_id]
  exact E.id_mem _

lemma mapRel_trans (G : Shape P ⥤ C) (E : MorphismProperty C) [E.IsStableUnderComposition]
    {U V W : Shape P} (huv : U ≤ V) (hvw : V ≤ W) (h : mapRel G E U V) (h' : mapRel G E V W) :
    mapRel G E U W := fun _ ↦ by
  rw [← homOfLE_comp huv hvw, G.map_comp]
  exact E.comp_mem _ _ (h huv) (h' hvw)

lemma isCancellative_mapRel (G : Shape P ⥤ C) (E : MorphismProperty C) [E.IsMultiplicative]
    (hcancel : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q)) :
    IsCancellative (mapRel G E) where
  refl := mapRel_refl G E
  trans := mapRel_trans G E
  cancel _ hvw h h' _ := (hcancel _ _ (h hvw)).1 (by
    rw [← G.map_comp, homOfLE_comp]
    exact h' _)

lemma IsExact.isStableUnderBaseChangeAgainst_mapRel (h : IsExact G) (E E' : MorphismProperty C)
    [E.IsStableUnderBaseChangeAgainst E'] :
    IsStableUnderBaseChangeAgainst (mapRel G E) (mapRel G E') := fun U V hU hV _ ↦ by
  have := MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong
    (P := E) _ (hV le_sup_right)
  exact MorphismProperty.IsStableUnderBaseChangeAlong.of_isPullback (h U V) (hU le_sup_left)

lemma IsExact.isStableUnderBaseChange_mapRel (h : IsExact G) (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] :
    IsStableUnderBaseChangeAgainst (mapRel G E) fun _ _ ↦ True := fun U V hU _ _ ↦
  MorphismProperty.of_isPullback (h U V) (hU le_sup_left)

end CategoryTheory.Cartesianization
