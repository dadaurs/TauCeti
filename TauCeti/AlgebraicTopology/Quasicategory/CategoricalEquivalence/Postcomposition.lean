/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# Postcomposition with a categorical equivalence

If `g : X ⟶ Y` is a categorical equivalence of quasicategories, then so is the postcomposition map
`Fun(E, X) ⟶ Fun(E, Y)`, for every simplicial set `E`
(`SSet.QCat.IsCategoricalEquivalence.ihom_map`). The dual statement for precomposition is
`SSet.QCat.IsCategoricalEquivalence.pre_app`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.7.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

/-- Internal postcomposition `Fun(Y, Z) ⟶ Fun(Fun(X, Y), Fun(X, Z))`, adjoint to the composition,
sends the vertex corresponding to `f : Y ⟶ Z` to the vertex corresponding to the postcomposition
map. -/
lemma curry_comp_app_ihomObj₀Equiv_symm {X Y Z : SSet.{u}} (f : Y ⟶ Z) :
    (curry (MonoidalClosed.comp X Y Z)).app _ ((ihomObj₀Equiv Y Z).symm f) =
      (ihomObj₀Equiv _ _).symm ((ihom X).map f) := by
  rw [ihomObj₀Equiv_symm_eq_unitHomEquiv, ihomObj₀Equiv_symm_eq_unitHomEquiv, ← unitHomEquiv_comp,
    ← curry_natural_left, whiskerLeft_curry'_comp]
  rfl

namespace QCat

variable {X Y : QCat.{u}}

/-- An invertible `2`-morphism `h ≅ h'` gives an invertible `2`-morphism between the postcomposition
maps `Fun(E, X) ⟶ Fun(E, Y)`. -/
lemma nonempty_iso_homMk_ihom_map {h h' : X ⟶ Y} (α : h ≅ h') (E : SSet.{u}) :
    Nonempty ((ObjectProperty.homMk ((ihom E).map h.hom) :
        (⟨(ihom E).obj X.obj, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom E).obj Y.obj, inferInstance⟩) ≅
      ObjectProperty.homMk ((ihom E).map h'.hom)) := by
  obtain ⟨e, he⟩ := exists_isEquivalence_of_iso α
  exact nonempty_iso_of_isEquivalence
    (α := (e.map (curry (MonoidalClosed.comp E X.obj Y.obj))).ofEq
      (curry_comp_app_ihomObj₀Equiv_symm _) (curry_comp_app_ihomObj₀Equiv_symm _))
    ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map _))

/-- Postcomposition `Fun(E, X) ⟶ Fun(E, Y)` with a categorical equivalence `g : X ⟶ Y` is a
categorical equivalence. -/
theorem IsCategoricalEquivalence.ihom_map {g : X ⟶ Y} (hg : IsCategoricalEquivalence g)
    (E : SSet.{u}) :
    IsCategoricalEquivalence (X := ⟨(ihom E).obj X.obj, inferInstance⟩)
      (Y := ⟨(ihom E).obj Y.obj, inferInstance⟩) (ObjectProperty.homMk ((ihom E).map g.hom)) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hg
  obtain ⟨α⟩ := nonempty_iso_homMk_ihom_map e.unit E
  obtain ⟨β⟩ := nonempty_iso_homMk_ihom_map e.counit E
  refine (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit (g := ObjectProperty.homMk ((ihom E).map e.inv.hom))
      (eqToIso ?_ ≪≫ α ≪≫ eqToIso ?_) (eqToIso ?_ ≪≫ β ≪≫ eqToIso ?_), rfl⟩
  all_goals ext1
  · exact ((ihom E).map_id X.obj).symm
  · exact (ihom E).map_comp e.hom.hom e.inv.hom
  · exact ((ihom E).map_comp e.inv.hom e.hom.hom).symm
  · exact (ihom E).map_id Y.obj

end QCat

end SSet
