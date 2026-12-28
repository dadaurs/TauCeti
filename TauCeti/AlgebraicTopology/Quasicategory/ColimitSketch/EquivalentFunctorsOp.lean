/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Opposites of equivalent functors

The opposites of two equivalent functors `X ⟶ Y` to a quasicategory are equivalent. The components
of a natural equivalence, read in the opposite quasicategory, are again equivalences, and
equivalences of functors are detected by their components.

## Main results

* `SSet.EquivalentFunctors.op`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.1 and Proposition 1.2.7.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.EquivalentFunctors

variable {X Y : SSet.{u}} [Quasicategory Y] {f g : X ⟶ Y}

/-- The opposites of equivalent functors are equivalent. -/
theorem op (h : EquivalentFunctors f g) :
    EquivalentFunctors (opFunctor.map f) (opFunctor.map g) := by
  obtain ⟨e, he⟩ := iff_exists_edge.1 h
  obtain ⟨H, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective e
  refine .symm (iff_exists_edge.2 ⟨(ihomEdgeEquiv _ _).symm H.op, ?_⟩)
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt] at he ⊢
  intro x
  have := he (opObjEquiv x)
  rw [← Edge.isEquivalence_opEquiv_iff] at this
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 this
  rw [Edge.opEquiv_edge, ihomEdgeEquiv_symm_map_evalAt_edge, ihomEdgeEquiv_symm_map_evalAt_edge,
    Homotopy.op_h]
  -- Both sides are values of `H.h` on `1`-simplices of `X ⊗ Δ[1]`, which agree in both components.
  refine congrArg (H.h.app (Opposite.op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map k.op (opObjEquiv x)) (Subsingleton.elim _ _)
  · exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

end SSet.EquivalentFunctors
