/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms

/-!
# Equivalences in the simplicial nerve detected by homotopy classes of morphisms

A morphism `f : x ⟶ y` of a simplicial category is an equivalence in the simplicial nerve if
precomposition with `f` is bijective on the morphisms up to edges of the mapping simplicial sets.
We only need surjectivity on the class of the identity of `x`, and injectivity on the
endomorphisms of `y`.

## Main results

* `CategoryTheory.SimplicialNerve.isEquivalence_edgeMk_of_edges`.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5.
-/

public section

open CategoryTheory SimplicialCategory

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A morphism along which restriction of morphisms is bijective up to edges of the mapping
simplicial sets is an equivalence in the simplicial nerve. -/
theorem isEquivalence_edgeMk_of_edges [(SimplicialNerve C).Quasicategory] {x y : C} {f : x ⟶ y}
    {g : y ⟶ x} (e : (sHom x x).Edge (homEquiv' x x (f ≫ g)) (homEquiv' x x (𝟙 x)))
    (h : ∀ k k' : y ⟶ y, Nonempty ((sHom x y).Edge (homEquiv' x y (f ≫ k))
      (homEquiv' x y (f ≫ k'))) → Nonempty ((sHom y y).Edge (homEquiv' y y k) (homEquiv' y y k'))) :
    (edgeMk f).IsEquivalence := by
  have h₁ : SSet.HomotopyCategory.homMk (edgeMk f) ≫ SSet.HomotopyCategory.homMk (edgeMk g) =
      𝟙 _ := by
    rw [homMk_edgeMk_comp, homMk_edgeMk_eq e, homMk_edgeMk_id]
  rw [SSet.Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  refine ⟨SSet.HomotopyCategory.homMk (edgeMk g), h₁, ?_⟩
  rw [homMk_edgeMk_comp, ← homMk_edgeMk_id]
  refine homMk_edgeMk_eq_iff.2 (h _ _ (homMk_edgeMk_eq_iff.1 ?_))
  rw [← homMk_edgeMk_comp, ← homMk_edgeMk_comp, ← homMk_edgeMk_comp, ← Category.assoc, h₁,
    Category.id_comp, homMk_edgeMk_id, Category.comp_id]

end CategoryTheory.SimplicialNerve
