/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The vectors killed by an element of the exterior algebra

For an element `x` of the exterior algebra of `M`, the vectors `v` with `x ∧ v = 0` form a submodule
of `M` (`ExteriorAlgebra.wedgeKer`). If `x` is a product of vectors, it contains these vectors. The
product `x ∧ v₁ ∧ ⋯ ∧ vₙ` depends only on the classes of the `vᵢ` modulo this submodule
(`ExteriorAlgebra.mul_ιMulti_eq_of_sub_mem_wedgeKer`), so an exterior product may be computed from
the bottom of a filtration upwards, modulo the steps already treated.
-/

public section

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The submodule of the vectors `v` with `x ∧ v = 0`. -/
def wedgeKer (x : ExteriorAlgebra R M) : Submodule R M :=
  (LinearMap.mulLeft R x ∘ₗ ι R).ker

/-- A vector `v` lies in `ExteriorAlgebra.wedgeKer x` exactly when `x ∧ v = 0`. -/
@[simp]
theorem mem_wedgeKer_iff {x : ExteriorAlgebra R M} {v : M} : v ∈ wedgeKer x ↔ x * ι R v = 0 := by
  simp [wedgeKer]

/-- A vector killed by `y` is killed by `x ∧ y`. -/
theorem wedgeKer_le_wedgeKer_mul_left (x y : ExteriorAlgebra R M) :
    wedgeKer y ≤ wedgeKer (x * y) := fun v hv ↦ by
  rw [mem_wedgeKer_iff] at hv ⊢
  rw [mul_assoc, hv, mul_zero]

/-- A vector killed by `x` is killed by `x ∧ w` for every vector `w`. -/
theorem wedgeKer_le_wedgeKer_mul_ι (x : ExteriorAlgebra R M) (w : M) :
    wedgeKer x ≤ wedgeKer (x * ι R w) := fun v hv ↦ by
  rw [mem_wedgeKer_iff] at hv ⊢
  rw [mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) w v), mul_neg, ← mul_assoc, hv,
    zero_mul, neg_zero]

/-- A vector killed by `x` is killed by `x ∧ w₁ ∧ ⋯ ∧ wₙ`. -/
theorem wedgeKer_le_wedgeKer_mul_ιMulti (x : ExteriorAlgebra R M) {n : ℕ} (w : Fin n → M) :
    wedgeKer x ≤ wedgeKer (x * ιMulti R n w) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [ιMulti_succ_apply, ← mul_assoc]
    exact (wedgeKer_le_wedgeKer_mul_ι x _).trans (ih _ _)

/-- The exterior product `v₁ ∧ ⋯ ∧ vₙ` kills its factors. -/
theorem mem_wedgeKer_ιMulti {n : ℕ} (v : Fin n → M) (i : Fin n) :
    v i ∈ wedgeKer (ιMulti R n v) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [ιMulti_succ_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact wedgeKer_le_wedgeKer_mul_ιMulti _ _ (by simp)
    · exact wedgeKer_le_wedgeKer_mul_left _ _ (ih _ j)

/-- The product `x ∧ v₁ ∧ ⋯ ∧ vₙ` depends only on the classes of the `vᵢ` modulo the vectors killed
by `x`. -/
theorem mul_ιMulti_eq_of_sub_mem_wedgeKer (x : ExteriorAlgebra R M) {n : ℕ} {v w : Fin n → M}
    (h : ∀ i, v i - w i ∈ wedgeKer x) : x * ιMulti R n v = x * ιMulti R n w := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h₀ : x * ι R (v 0) = x * ι R (w 0) := by
      rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← mem_wedgeKer_iff]
      exact h 0
    rw [ιMulti_succ_apply, ιMulti_succ_apply, ← mul_assoc, ← mul_assoc, h₀]
    exact ih _ fun i ↦ wedgeKer_le_wedgeKer_mul_ι x _ (h i.succ)

end ExteriorAlgebra
