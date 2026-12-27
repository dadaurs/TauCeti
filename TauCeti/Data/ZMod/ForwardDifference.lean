/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# First differences on cyclic groups

A cyclic difference equation is solvable exactly when the sum around one
period vanishes. Pulling back to a longer cycle removes the obstruction
when the ratio of the two periods kills the sum.
-/

public section

namespace ZMod

open Finset

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M]

/-- Criterion for a function on a finite cyclic group to be a forward difference. -/
theorem exists_forward_difference_iff (f : ZMod n → M) :
    (∃ F : ZMod n → M, ∀ x, F (x + 1) - F x = f x) ↔
      ∑ i ∈ range n, f i = 0 := by
  constructor
  · rintro ⟨F, h⟩
    have H : ∀ j : ℕ, ∑ i ∈ range j, f i = F j - F 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ, ih, ← h, Nat.cast_succ]
        rw [add_comm, sub_add_sub_cancel]
    rw [H, natCast_self, sub_self]
  · intro h
    let S (j : ℕ) := ∑ i ∈ range j, f i
    refine ⟨fun x ↦ S x.val, fun x ↦ ?_⟩
    have e : S (x + 1).val = S (x.val + 1) := by
      rw [show x + 1 = ((x.val + 1 : ℕ) : ZMod n) by simp, val_natCast]
      have hx := x.val_lt
      by_cases hlt : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show x.val + 1 = n by omega, Nat.mod_self]
        exact (sum_range_zero _).trans h.symm
    change S (x + 1).val - S x.val = f x
    rw [e, show S (x.val + 1) = S x.val + f x by
      simp only [S, sum_range_succ, natCast_zmod_val], add_sub_cancel_left]

/-- A longer cycle kills the obstruction if the covering degree kills the period sum. -/
theorem exists_forward_difference_cast {d : ℕ} [NeZero d] (f : ZMod n → M)
    (h : d • ∑ i ∈ range n, f i = 0) :
    ∃ F : ZMod (n * d) → M, ∀ x, F (x + 1) - F x =
      f (castHom (dvd_mul_right n d) (ZMod n) x) := by
  apply (exists_forward_difference_iff (fun x ↦ f (castHom _ _ x))).mpr
  simp only [map_natCast]
  suffices ∀ b : ℕ, ∑ i ∈ range (n * b), f i = b • ∑ i ∈ range n, f i from
    (this d).trans h
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
    simp only [Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul, zero_add]

end ZMod
