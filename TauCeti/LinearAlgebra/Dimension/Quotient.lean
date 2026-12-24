/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Codimensions of nested subspaces

A subspace of finite codimension has a larger codimension than every subspace that strictly contains
it. The ambient space may be infinite-dimensional, so this does not follow from the corresponding
statement `Submodule.finrank_lt_finrank_of_lt` about dimensions.

## Main results

* `Submodule.finrank_quotient_lt_finrank_quotient_of_lt`: if `S < T` and `V ⧸ S` is
  finite-dimensional, then `dim (V ⧸ T) < dim (V ⧸ S)`.
-/

public section

open Module

namespace Submodule

/-- If a subspace `S` of finite codimension is strictly contained in `T`, then the codimension of
`T` is less than that of `S`. -/
theorem finrank_quotient_lt_finrank_quotient_of_lt {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {S T : Submodule K V} [Module.Finite K (V ⧸ S)] (h : S < T) :
    finrank K (V ⧸ T) < finrank K (V ⧸ S) := by
  have hsurj := factor_surjective h.le
  have := Module.Finite.of_surjective _ hsurj
  refine (LinearMap.finrank_le_finrank_of_surjective hsurj).lt_of_ne fun heq ↦ h.not_ge ?_
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq.symm).mpr hsurj
  exact fun x hx ↦ (Quotient.mk_eq_zero S).mp
    (hinj (((Quotient.mk_eq_zero T).mpr hx).trans (map_zero _).symm))

end Submodule
