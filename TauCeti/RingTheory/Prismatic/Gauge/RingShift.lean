/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingCommute
public import TauCeti.RingTheory.Prismatic.Gauge.RingMonomial
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The weighted shift representation of the gauge chart

The two coordinates act by weighted shifts of the standard basis of
finitely supported sequences. Evaluating this action at the origin
recovers the coefficients of all normal monomials. No cancellation of p
is involved, so these formulas work after arbitrary base change.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open Finsupp

variable (W : Type*) [CommRing W] (p : ℕ)

/-- Shift up in degree, paying a factor of p on negative degrees. -/
def shiftT : Module.End W (ℤ →₀ W) :=
  linearCombination W fun i : ℤ ↦ single (i + 1) (if i < 0 then (p : W) else 1)

/-- Shift down in degree, paying a factor of p on positive degrees. -/
def shiftU : Module.End W (ℤ →₀ W) :=
  linearCombination W fun i : ℤ ↦ single (i - 1) (if 0 < i then (p : W) else 1)

theorem shiftT_single (i : ℤ) (a : W) :
    shiftT W p (single i a) = single (i + 1) (a * if i < 0 then (p : W) else 1) := by
  rw [shiftT, linearCombination_single, Finsupp.smul_single, smul_eq_mul]

theorem shiftU_single (i : ℤ) (a : W) :
    shiftU W p (single i a) = single (i - 1) (a * if 0 < i then (p : W) else 1) := by
  rw [shiftU, linearCombination_single, Finsupp.smul_single, smul_eq_mul]

theorem shiftT_mul_shiftU : shiftT W p * shiftU W p = p := by
  apply Finsupp.lhom_ext
  intro i a
  rw [mul_apply_eq_comp, shiftU_single, shiftT_single, sub_add_cancel,
    natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul W, Finsupp.smul_single, smul_eq_mul]
  split_ifs with h₁ h₂ <;> first | omega | simp [mul_comm]

theorem shiftU_mul_shiftT : shiftU W p * shiftT W p = p := by
  apply Finsupp.lhom_ext
  intro i a
  rw [mul_apply_eq_comp, shiftT_single, shiftU_single, add_sub_cancel_right,
    natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul W, Finsupp.smul_single, smul_eq_mul]
  split_ifs with h₁ h₂ <;> first | omega | simp [mul_comm]

/-- Action by weighted shifts. -/
def shift : ReesRing W p →ₐ[W] Module.End W (ℤ →₀ W) :=
  liftCommute p (shiftT W p) (shiftU W p)
    ((shiftT_mul_shiftU W p).trans (shiftU_mul_shiftT W p).symm) (shiftT_mul_shiftU W p)

@[simp]
theorem shift_t : shift W p (t W p) = shiftT W p := liftCommute_t _ _ _ _ _

@[simp]
theorem shift_u : shift W p (u W p) = shiftU W p := liftCommute_u _ _ _ _ _

theorem shift_t_pow (n : ℕ) :
    shift W p (t W p ^ n) (single 0 1) = single (n : ℤ) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, shift_t, shiftT_single,
      ite_eq_right (by omega)]
    simp

theorem shift_u_pow (n : ℕ) :
    shift W p (u W p ^ n) (single 0 1) = single (-(n : ℤ)) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, shift_u, shiftU_single,
      ite_eq_right (by omega)]
    simp [sub_eq_add_neg, add_comm]

/-- Reading coefficients by evaluating at the unit vector at zero. -/
def read : ReesRing W p →ₗ[W] (ℤ →₀ W) :=
  (LinearMap.applyₗ (R := W) (single 0 1)).comp (shift W p).toLinearMap

@[simp]
theorem read_monomial (i : ℤ) : read W p (monomial W p i) = single i 1 := by
  change shift W p (monomial W p i) (single 0 1) = _
  cases i with
  | ofNat n => exact (congrArg (fun z ↦ shift W p z (single 0 1))
      (monomial_natCast W p n)).trans (shift_t_pow W p n)
  | negSucc n => exact (congrArg (fun z ↦ shift W p z (single 0 1))
      (monomial_neg_natCast W p (n + 1))).trans (shift_u_pow W p (n + 1))

end TauCeti.Prismatic.Gauge
