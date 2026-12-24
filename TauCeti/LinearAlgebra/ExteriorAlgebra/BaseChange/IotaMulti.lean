/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange

/-!
# Extension of scalars of exterior products

The comparison `ExteriorAlgebra.baseChangeEquiv` of `A ⊗[R] ⋀ M` with the exterior algebra of
`A ⊗[R] M` sends `a ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to `a • (1 ⊗ v₁) ∧ ⋯ ∧ (1 ⊗ vₙ)`. In a fixed degree this is
Mathlib's `exteriorPower.baseChangeEquiv_tmul_ιMulti`.
-/

public section

open TensorProduct

namespace ExteriorAlgebra

/-- The base change comparison of exterior algebras sends `a ⊗ (v₁ ∧ ⋯ ∧ vₙ)` to
`a • (1 ⊗ v₁) ∧ ⋯ ∧ (1 ⊗ vₙ)`. -/
@[simp]
theorem baseChangeEquiv_tmul_ιMulti {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (a : A) {n : ℕ} (v : Fin n → M) :
    baseChangeEquiv R M A (a ⊗ₜ ιMulti R n v) = a • ιMulti A n fun i ↦ 1 ⊗ₜ v i := by
  rw [← AlgEquiv.eq_symm_apply, map_smul, baseChangeEquiv_symm_ιMulti_tmul R M A (fun _ ↦ 1),
    Finset.prod_const_one, smul_tmul', smul_eq_mul, mul_one]

end ExteriorAlgebra
