/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopOpposite

/-!
# Opposites of stable quasicategories

The opposite of a stable quasicategory is stable, since a square is a pullback square in the
opposite exactly when it is a pushout square.

## Main results

* `SSet.IsStable.op`: the opposite of a stable quasicategory is stable.

## References

* J. Lurie, *Higher Algebra*, Remark 1.1.1.13.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace SSet

variable {C : SSet.{u}} [C.Quasicategory]

/-- **The opposite of a stable quasicategory is stable.** -/
instance IsStable.op [C.IsStable] : C.op.IsStable := by
  let j : C.op.op ⟶ C := (opFunctorCompOpFunctorIso.app C).hom
  have : IsIso j := inferInstanceAs (IsIso (opFunctorCompOpFunctorIso.app C).hom)
  refine .of_exists_isLimit_of_exists_isColimit (HasZeroVertex.op IsStable.hasZeroVertex)
    (fun p ↦ exists_isLimit_op p) (fun p ↦ ?_) fun σ ↦ ?_
  · rw [coslice.exists_isColimit_iff_exists_isLimit_op]
    let e := horn.opIso.{u} 2 0
    exact (slice.exists_isLimit_iff_of_isIso (p := opFunctor.map p)
      (q := e.inv ≫ opFunctor.map p ≫ j) e.inv j rfl).1 (exists_isLimit (X := C) _)
  · rw [square.isPullbackSquare_iff_isPushoutSquare_op, ← square.isPushoutSquare_comp_iff _ j,
      square.isPushoutSquare_iff_isPullbackSquare_op σ, ← square.isPullbackSquare_comp_iff _ j]
    exact (isPullbackSquare_iff_isPushoutSquare _).symm

end SSet
