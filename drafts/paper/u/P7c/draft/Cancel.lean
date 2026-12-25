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

Over a field, a nonzero vector `w` can be cancelled in `v ⊗ w = v' ⊗ w`, because some linear form
takes the value `1` at `w` (`TauCeti.tmul_left_injective_of_ne_zero`).
-/

public section

open TensorProduct

namespace TauCeti

/-- Over a field, tensoring with a nonzero vector `w` is injective. -/
theorem tmul_left_injective_of_ne_zero {K W : Type*} [Semifield K] [AddCommMonoid W] [Module K W]
    [Module.Projective K W] {w : W} (hw : w ≠ 0) (V : Type*) [AddCommMonoid V] [Module K V] :
    Function.Injective fun v : V ↦ v ⊗ₜ[K] w := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hw
  intro v v' h
  simpa [hφ] using congr(TensorProduct.rid K V (φ.lTensor V $h))

end TauCeti
