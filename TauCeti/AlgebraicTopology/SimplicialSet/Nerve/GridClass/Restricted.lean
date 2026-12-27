/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridClass.Bisimplicial
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.StrictSegal

/-!
# The restricted diagonal of the bisimplicial set of grids

Restricting grids of a class to their upper triangles gives a categorical equivalence
by Liu and Zheng's restricted-diagonal theorem. The ordinary nerve is strict Segal,
so restriction to the diagonal of a grid factors uniquely through this comparison.
Consequently, the gluing theorem for the map to the ordinary nerve can be tested on
the restricted diagonal. No closure assumptions on the two classes of morphisms
are needed for this reduction.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 4.26, Theorem 4.27 and Corollary 0.2.
-/

public section

open CategoryTheory MonoidalClosed SSet

universe u v

namespace TauCeti.GridClass

variable {C : Type u} [Category.{v} C] (G : GridClass C)

/-- Restrict each square grid to its upper triangle. -/
def toRestrictedDiagonal :
    G.squareNerve ⟶ restrictedDiagonal G.biNerve :=
  G.squareNerveIsoDiagonal.hom ≫ restrictedDiagonalMap _

/-- A square grid is restricted by precomposing its representing map with the inclusion
of the compactification bisimplex. -/
lemma toRestrictedDiagonal_app_apply {n : SimplexCategoryᵒᵖ}
    (F : G.squareNerve.obj n) :
    G.toRestrictedDiagonal.app n F =
      compactificationBisimplexToBisimplex.app n.unop ≫
        G.squareNerveIsoDiagonal.hom.app n F :=
  restrictedDiagonalMap_app_apply _ _

/-- Restrict a compatible family of upper-triangular grids to the diagonal, by strict
descent of the diagonal map on square grids. -/
noncomputable def restrictedDiagonalToNerve :
    restrictedDiagonal G.biNerve ⟶ nerve C :=
  (restrictedDiagonalHomEquiv _ _).symm
    (G.squareNerveIsoDiagonal.inv ≫ G.squareNerveToNerve)

/-- The diagonal map on square grids factors through restriction to upper triangles. -/
@[reassoc (attr := simp)]
lemma toRestrictedDiagonal_comp_restrictedDiagonalToNerve :
    G.toRestrictedDiagonal ≫ G.restrictedDiagonalToNerve =
      G.squareNerveToNerve := by
  rw [toRestrictedDiagonal, restrictedDiagonalToNerve,
    Category.assoc, restrictedDiagonalMap_restrictedDiagonalHomEquiv_symm, Iso.hom_inv_id_assoc]

/-- The triangle characterizes the map on upper triangles uniquely. -/
theorem restrictedDiagonalToNerve_unique
    (w : restrictedDiagonal G.biNerve ⟶ nerve C)
    (h : G.toRestrictedDiagonal ≫ w = G.squareNerveToNerve) :
    w = G.restrictedDiagonalToNerve := by
  apply (restrictedDiagonalHomEquiv _ _).injective
  rw [restrictedDiagonalHomEquiv_apply, restrictedDiagonalHomEquiv_apply]
  apply (cancel_epi G.squareNerveIsoDiagonal.hom).mp
  exact h.trans (toRestrictedDiagonal_comp_restrictedDiagonalToNerve
    G).symm

variable (Q : SSet.{max u v}) [Q.Quasicategory]

/-- Restriction to upper triangles is a categorical equivalence for arbitrary morphism
properties on an ordinary category. -/
theorem toRestrictedDiagonal_isEquivalence_hoFunctor :
    (hoFunctor.map
      ((pre G.toRestrictedDiagonal).app Q)).toFunctor.IsEquivalence := by
  exact (isEquivalence_hoFunctor_map_pre_comp_iff _ _ _
    (isEquivalence_hoFunctor_map_pre_of_isIso G.squareNerveIsoDiagonal.hom Q)).2
    (restrictedDiagonalMap_isEquivalence_hoFunctor G.biNerve Q)

/-- To test the gluing comparison against a quasicategory, it suffices to test its
factor on the restricted diagonal. -/
theorem squareNerveToNerve_isEquivalence_hoFunctor_iff_restricted :
    (hoFunctor.map ((pre G.squareNerveToNerve).app Q)).toFunctor.IsEquivalence ↔
      (hoFunctor.map
        ((pre G.restrictedDiagonalToNerve).app Q)).toFunctor.IsEquivalence := by
  rw [← toRestrictedDiagonal_comp_restrictedDiagonalToNerve]
  exact isEquivalence_hoFunctor_map_pre_comp_iff _ _ _
    (G.toRestrictedDiagonal_isEquivalence_hoFunctor Q)

end TauCeti.GridClass
