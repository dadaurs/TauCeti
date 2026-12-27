/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Representability

/-!
# Limits in presentable quasicategories

A presentable quasicategory is defined by the existence of small colimits and of generators. We show
that it also has small limits (`SSet.IsPresentable.hasLimitsOfSize`).

Let `p : K ⟶ C` be a small diagram. A limit cone is a terminal vertex of the slice `C_{/p}`. The
projection `C_{/p} ⟶ C` is a right fibration, its fibres are the spaces of cones with a given apex,
which are small, and it creates small colimits. So `C_{/p}` has a terminal vertex by the
representability criterion for right fibrations over a presentable quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.5.2.4.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet

variable (C : SSet.{max w u}) [C.Quasicategory]

/-- **A presentable quasicategory has small limits.** -/
instance IsPresentable.hasLimitsOfSize [IsPresentable.{w, u} C] : HasLimitsOfSize.{w, u} C where
  exists_isLimit K p := by
    have := IsAccessible.isLocallySmall.{w} C
    have : Small.{w} (Σ n : ℕ, (uliftFunctor.{u}.obj K) _⦋n⦌) :=
      small_of_injective (β := Σ n : ℕ, K _⦋n⦌)
        (f := Sigma.map id fun n ↦ (uliftFunctorObjEquiv K (op ⦋n⦌)).symm)
        (Function.injective_id.sigma_map fun _ ↦ Equiv.injective _)
    simp_rw [slice.isLimit_iff]
    exact exists_isTerminalVertex_of_rightFibration.{w, u} (slice.π p)
      (slice.hasSmallSpaceModel_fiber p)

end SSet
