/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
import TauCeti.Algebra.Ring.GeomSum

/-!
# Exact digit formula for q-factorials

The q-factorial is a product of the factors `[p]_(q^(p^i))` with Legendre
exponents, times explicit q-integers of indices prime to `p` when `p` is prime.
This identity in a commutative semiring determines the normalization of the
digit monomials, including after base change to rings with zero divisors.
-/

public section

namespace TauCeti.QCrys

open Finset

variable {A : Type*} [CommSemiring A] (q : A) (p : ℕ)

/-- The factors of `[n]_q!` whose indices are not multiples of `p`. -/
@[expose] def qFactorialAway (n : ℕ) : A :=
  ∏ i ∈ range n, if p ∣ i + 1 then 1 else qInteger q (i + 1)

/-- Separate the multiples of `p` from the remaining factors exactly. -/
theorem qFactorial_eq_mul_away (n : ℕ) :
    qFactorial q n = qInteger q p ^ (n / p) * qFactorialAway q p n *
      qFactorial (q ^ p) (n / p) := by
  induction n with
  | zero => simp [qFactorialAway]
  | succ n ih =>
    rw [qFactorial_succ, ← qInteger_eq_sum, ih, qFactorialAway, qFactorialAway, prod_range_succ]
    by_cases h : p ∣ n + 1
    · have he : qInteger q (n + 1) = qInteger q p * qInteger (q ^ p) (n / p + 1) := by
        rw [← Nat.succ_div_of_dvd h, qInteger_eq_sum, qInteger_eq_sum, qInteger_eq_sum,
          ← geom_sum_range_mul, Nat.mul_div_cancel' h]
      rw [ite_eq_left h, Nat.succ_div_of_dvd h, he, qFactorial_succ, ← qInteger_eq_sum,
        pow_succ, mul_one]
      ac_rfl
    · rw [ite_eq_right h, Nat.succ_div_of_not_dvd h]
      ac_rfl

/-- The exact factorization after removing the first `k` levels of multiples of `p`.
The last q-factorial is one once all digits are accounted for. -/
theorem qFactorial_eq_prod_digits_mul (n k : ℕ) :
    qFactorial q n =
      (∏ i ∈ range k, qInteger (q ^ p ^ i) p ^ (n / p ^ (i + 1))) *
      (∏ i ∈ range k, qFactorialAway (q ^ p ^ i) p (n / p ^ i)) *
      qFactorial (q ^ p ^ k) (n / p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, qFactorial_eq_mul_away (q ^ p ^ k) p, prod_range_succ, prod_range_succ,
      Nat.div_div_eq_div_mul, ← pow_succ, ← pow_mul, ← pow_succ]
    ac_rfl

/-- Legendre's formula with all residual factors, in any commutative semiring. -/
theorem qFactorial_eq_prod_digits {n k : ℕ} (hn : n < p ^ k) :
    qFactorial q n =
      (∏ i ∈ range k, qInteger (q ^ p ^ i) p ^ (n / p ^ (i + 1))) *
      ∏ i ∈ range k, qFactorialAway (q ^ p ^ i) p (n / p ^ i) := by
  simpa only [Nat.div_eq_of_lt hn, qFactorial_zero, mul_one] using
    qFactorial_eq_prod_digits_mul q p n k

/-- The residual factors commute with base change. -/
theorem map_qFactorialAway {B : Type*} [CommSemiring B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (f : F) (n : ℕ) :
    f (qFactorialAway q p n) = qFactorialAway (f q) p n := by
  simp only [qFactorialAway, map_prod, apply_ite f, map_one, map_qInteger]

end TauCeti.QCrys
