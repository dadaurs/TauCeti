/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Units
public import Mathlib.RingTheory.WittVector.Truncated

/-!
# Inverting a Witt vector by truncations

The inverses of unit truncations form a compatible sequence. Over a
p-nilpotent ring, a unit in the zeroth coordinate already implies that
every ghost component is a unit.
-/

public section

namespace TauCeti.Prismatic.WCart

open WittVector

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- A Witt vector is invertible precisely when each of its finite truncations is. -/
theorem isUnit_iff_truncations (x : WittVector p R) :
    IsUnit x ↔ ∀ n, IsUnit (truncate n x) := by
  refine ⟨fun hx n ↦ hx.map _, fun hx ↦ ?_⟩
  choose y hy using fun n ↦ (hx n).exists_right_inv
  have compat {n m : ℕ} (h : n ≤ m) : TruncatedWittVector.truncate h (y m) = y n := by
    apply (hx n).mul_left_cancel
    rw [hy, ← TruncatedWittVector.truncate_wittVector_truncate h, ← map_mul, hy, map_one]
  let w := WittVector.mk p (fun n ↦ (y (n + 1)).coeff ⟨n, Nat.lt_succ_self n⟩)
  have hw (n : ℕ) : truncate n w = y n := by
    ext i
    rw [WittVector.coeff_truncate]
    refine (congrArg (fun t ↦ t.coeff (⟨i.val, Nat.lt_succ_self i.val⟩ : Fin (i.val + 1)))
      (compat (n := i.val + 1) (m := n) i.isLt).symm).trans ?_
    rw [TruncatedWittVector.coeff_truncate]
    rfl
  refine IsUnit.of_mul_eq_one w (WittVector.ext fun n ↦ ?_)
  have eq : truncate (n + 1) (x * w) = truncate (n + 1) (1 : WittVector p R) := by
    rw [map_mul, hw, hy, map_one]
  exact congrArg (fun t ↦ t.coeff (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))) eq

/-- On a p-nilpotent ring, the higher ghost components of a Witt vector with
unit constant term are units even in mixed characteristic. -/
theorem isUnit_ghost_of_isUnit_zero (h : IsNilpotent (p : R)) {x : WittVector p R}
    (hx : IsUnit (x.coeff 0)) (n : ℕ) : IsUnit (ghostComponent n x) := by
  rw [eq_teichmuller_add_verschiebung_shift x, map_add, ghostComponent_teichmuller]
  cases n with
  | zero =>
    rw [ghostComponent_zero_verschiebung, add_zero]
    exact hx.pow _
  | succ n =>
    rw [ghostComponent_verschiebung]
    exact ((Commute.all _ _).isNilpotent_mul_right h).isUnit_add_left_of_commute
      (hx.pow _) (Commute.all _ _)

end TauCeti.Prismatic.WCart
