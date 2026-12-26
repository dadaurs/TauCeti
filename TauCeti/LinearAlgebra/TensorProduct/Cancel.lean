/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cancellation of nonzero vectors in tensor products

A nonzero vector `w` of a projective module over a domain can be cancelled in `v ⊗ w = v' ⊗ w`, if
`v` and `v'` are vectors of a torsion-free module, for instance vectors of vector spaces over a
field (`TauCeti.tmul_left_injective_of_ne_zero`). Some linear form does not vanish at `w`, and it
contracts the equation to `r • v = r • v'` with `r ≠ 0`. See `TauCeti.tmul_ne_zero` for the
nonvanishing of `v ⊗ w`.
-/

public section

open TensorProduct

namespace TauCeti

/-- Over a domain, for instance a field, tensoring with a nonzero vector `w` of a projective module
is injective on every torsion-free module. -/
theorem tmul_left_injective_of_ne_zero {R W : Type*} [CommSemiring R] [IsCancelMulZero R]
    [AddCommMonoid W] [Module R W] [Module.Projective R W] {w : W} (hw : w ≠ 0) (V : Type*)
    [AddCommMonoid V] [Module R V] [Module.IsTorsionFree R V] :
    Function.Injective fun v : V ↦ v ⊗ₜ[R] w := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R hw
  intro v v' h
  exact smul_right_injective V hφ (by simpa using congr(TensorProduct.rid R V (φ.lTensor V $h)))

end TauCeti
