/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations

/-!
# The Barr–Beck condition and equivalences of the target

The Barr–Beck condition for a functor `G : E ⟶ C` is invariant under composition with a categorical
equivalence `C ⟶ D`. The essential point is that a simplicial object is split as soon as its image
under a categorical equivalence is.

## Main results

* `SSet.IsSplitSimplicialObject.of_comp_of_isCategoricalEquivalence`
* `SSet.IsBarrBeck.comp_right_of_isCategoricalEquivalence`

## References

* J. Lurie, *Higher Algebra*, Theorem 4.7.3.5.
-/

public section

universe u

open CategoryTheory Simplicial SSet.QCat

namespace SSet

variable {C D : QCat.{u}} {K : C ⟶ D}

/-- A simplicial object is split if its image under a categorical equivalence is. -/
theorem IsSplitSimplicialObject.of_comp_of_isCategoricalEquivalence
    (hK : IsCategoricalEquivalence K) {p : simplicialShape.{u} ⟶ C.obj}
    (hp : IsSplitSimplicialObject (p ≫ K.hom)) : IsSplitSimplicialObject p := by
  obtain ⟨S, hS⟩ := (isSplitSimplicialObject_iff _).1 hp
  obtain ⟨L, hL, -⟩ := hK.exists_equivalentFunctors
  have h : EquivalentFunctors (simplicialShape.toSplit ≫ S ≫ L) p := by
    rw [← Category.assoc, hS, Category.assoc]
    exact (hL.comp_left p).trans (.of_eq (Category.comp_id p))
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h
  obtain ⟨S', -, -, h'⟩ := exists_comp_eq_of_isEquivalence simplicialShape.toSplit (S ≫ L) e he
  exact (isSplitSimplicialObject_iff _).2 ⟨S', h'⟩

/-- The Barr–Beck condition is invariant under categorical equivalences of the target. -/
theorem IsBarrBeck.comp_right_of_isCategoricalEquivalence {E : SSet.{u}} {G : E ⟶ C.obj}
    (hG : IsBarrBeck G) (hK : IsCategoricalEquivalence K) : IsBarrBeck (G ≫ K.hom) := by
  have := hK.isFullyFaithful
  refine ⟨fun _ _ e he ↦ ?_, fun p hp ↦ ?_, fun φ hp hφ ↦ ?_⟩
  · exact hG.isEquivalence_of_map e ((Edge.isEquivalence_map_iff_of_isFullyFaithful K.hom _).1
      ((Edge.isEquivalence_iff_of_edge_eq rfl).1 he))
  · exact hG.exists_isColimitCocone p (.of_comp_of_isCategoricalEquivalence hK
      (by rwa [Category.assoc]))
  · rw [← Category.assoc, hK.isColimitCocone_comp_iff]
    exact hG.isColimitCocone_comp φ (.of_comp_of_isCategoricalEquivalence hK
      (by rwa [Category.assoc])) hφ

end SSet
