/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of matrices that are triangular for weights

Give the rows and the columns of a square matrix `M` weights `r i` and `c j` in a linearly ordered
commutative additive monoid, such as `ℕ`, and let `M i j = 0` unless `r i ≤ c j`. This is block
triangularity, except that the rows and the columns may have different weights. If `det M ≠ 0`, then
`∑ i, r i ≤ ∑ j, c j` (`Matrix.sum_le_sum_of_det_ne_zero`). If both sums agree and the monoid is
cancellative, only the entries with `r i = c j` contribute to the determinant
(`Matrix.det_eq_det_ite_of_sum_eq`).

An example is the matrix between two bases of a filtered vector space that are adapted to the
filtration, with the weights given by the filtration: its determinant is that of the matrix between
the bases of the associated graded space.
-/

public section

namespace Matrix

variable {n R Γ : Type*} [Fintype n] [DecidableEq n] [CommRing R] [AddCommMonoid Γ] [LinearOrder Γ]
  {M : Matrix n n R} {r c : n → Γ}

/-- If `M i j = 0` unless `r i ≤ c j`, and `det M ≠ 0`, the sum of the weights `r` of the rows is at
most that of the weights `c` of the columns. -/
theorem sum_le_sum_of_det_ne_zero [IsOrderedAddMonoid Γ] (hM : ∀ i j, c j < r i → M i j = 0)
    (hdet : M.det ≠ 0) : ∑ i, r i ≤ ∑ j, c j := by
  rw [det_apply'] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  rw [← Equiv.sum_comp σ r]
  refine Finset.sum_le_sum fun j _ ↦ not_lt.1 fun hj ↦ hσ ?_
  rw [Finset.prod_eq_zero (f := fun i ↦ M (σ i) i) (Finset.mem_univ j) (hM _ _ hj), mul_zero]

/-- If `M i j = 0` unless `r i ≤ c j`, and the weights `r` of the rows and `c` of the columns have
the same sum, only the entries with `r i = c j` contribute to the determinant of `M`. -/
theorem det_eq_det_ite_of_sum_eq [IsOrderedCancelAddMonoid Γ]
    (hM : ∀ i j, c j < r i → M i j = 0) (hsum : ∑ i, r i = ∑ j, c j) :
    M.det = (of fun i j ↦ if r i = c j then M i j else 0).det := by
  rw [det_apply', det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  by_cases h : ∀ j, r (σ j) ≤ c j
  · -- As the sums agree, all these inequalities are equalities.
    have := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ h j).1 ((Equiv.sum_comp σ r).trans hsum)
    exact Finset.prod_congr rfl fun j hj ↦ by simp [this j hj]
  · -- Otherwise both products have a factor zero.
    push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (f := fun i ↦ M (σ i) i) (Finset.mem_univ j) (hM _ _ hj),
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.ne'])]

end Matrix
