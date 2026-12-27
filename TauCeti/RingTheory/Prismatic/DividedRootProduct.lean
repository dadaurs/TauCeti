/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.DividedRootNygaard
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Products of normalized powers without cancelling q-factorials

The coefficient of `b (m+n)` in `b m * b n` is a product of the shifted
q-integers contributed by carries, adjusted by the prime-to-p factors.
It specializes along any ring homomorphism from the coefficient ring,
even if q-factorials become zero divisors in the target.
-/

public noncomputable section

namespace TauCeti

open QCrys

namespace QCrys

variable {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} [hp : Fact p.Prime] {q : A}

/-- The contribution of the base-p carries, before normalization. -/
def qCarryProduct (q : A) (p m n : ℕ) : A :=
  ∏ i ∈ Finset.range (m + n), qInteger (q ^ p ^ i) p ^
    ((m + n) / p ^ (i + 1) - m / p ^ (i + 1) - n / p ^ (i + 1))

/-- The multiplication coefficient of two q-divided powers in the rank-one tower. -/
def qCarryCoeff (q : A) (p m n : ℕ) : A :=
  Ring.inverse (qDigitWeight q p m (m + n) * qDigitWeight q p n (m + n)) *
    (qCarryProduct q p m n * qDigitWeight q p (m + n) (m + n))

variable (h : (p : A) ∈ Ring.jacobson A) (hd : qInteger q p ∈ Ring.jacobson A)

include h hd in
/-- Removing both unit denominators leaves the carry contribution times
the residual factors of the combined exponent. -/
theorem weight_mul_qCarryCoeff (m n : ℕ) :
    qDigitWeight q p m (m + n) * qDigitWeight q p n (m + n) * qCarryCoeff q p m n =
      qCarryProduct q p m n * qDigitWeight q p (m + n) (m + n) :=
  Ring.mul_inverse_cancel_left _ _ ((isUnit_qDigitWeight h hd m _).mul
    (isUnit_qDigitWeight h hd n _))

include h hd in
/-- The coefficient commutes with arbitrary specializations from the base. -/
theorem map_qCarryCoeff (f : A →+* B) (m n : ℕ) :
    f (qCarryCoeff q p m n) = qCarryCoeff (f q) p m n := by
  have hu := (isUnit_qDigitWeight h hd m (m + n)).mul (isUnit_qDigitWeight h hd n (m + n))
  rw [qCarryCoeff, map_mul, hu.map_ringInverse]
  simp only [qCarryCoeff, qCarryProduct, map_prod, map_mul, map_pow, map_qInteger, map_qDigitWeight]

private theorem combine_carries (q : A) (p m n : ℕ) :
    (∏ i ∈ Finset.range (m + n), qInteger (q ^ p ^ i) p ^ (m / p ^ (i + 1))) *
      (∏ i ∈ Finset.range (m + n), qInteger (q ^ p ^ i) p ^ (n / p ^ (i + 1))) *
      qCarryProduct q p m n =
    ∏ i ∈ Finset.range (m + n), qInteger (q ^ p ^ i) p ^ ((m + n) / p ^ (i + 1)) := by
  rw [qCarryProduct, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, ← pow_add, Nat.sub_sub, Nat.add_sub_of_le Nat.div_add_div_le_add_div]

open Polynomial in
/-- Clearing the residual weights expresses the Gaussian binomial by the
base-p carries. Cancellation takes place only over the universal polynomial ring. -/
theorem weight_mul_gaussianBinomial (q : A) (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    qDigitWeight q p m (m + n) * qDigitWeight q p n (m + n) * gaussianBinomial q (m + n) m =
      qCarryProduct q p m n * qDigitWeight q p (m + n) (m + n) := by
  suffices hX : qDigitWeight (X : ℤ[X]) p m (m + n) * qDigitWeight X p n (m + n) *
      gaussianBinomial X (m + n) m = qCarryProduct X p m n * qDigitWeight X p (m + n) (m + n) by
    simpa only [map_mul, map_gaussianBinomial, map_qDigitWeight, qCarryProduct, map_prod,
      map_pow, map_qInteger, aeval_X] using congrArg (aeval q) hX
  have hs : m + n < p ^ (m + n) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hm := (Nat.le_add_right m n).trans_lt hs
  have hn := (Nat.le_add_left n m).trans_lt hs
  have he := gaussianBinomial_add_mul_qFactorial_mul_qFactorial (X : ℤ[X]) m n
  have hz := mul_ne_zero (qFactorial_X_ne_zero (R := ℤ) m) (qFactorial_X_ne_zero n)
  rw [mul_assoc, mul_comm] at he
  rw [qFactorial_eq_prod_mul_qDigitWeight X p hm,
    qFactorial_eq_prod_mul_qDigitWeight X p hn, mul_mul_mul_comm] at he hz
  rw [mul_assoc, qFactorial_eq_prod_mul_qDigitWeight X p hs,
    ← combine_carries X p m n, mul_assoc _ (qCarryProduct X p m n)] at he
  exact mul_left_cancel₀ (left_ne_zero_of_mul hz) he

include h hd in
/-- The carry coefficient is the Gaussian binomial, even when the q-factorials
are zero divisors. -/
theorem qCarryCoeff_eq_gaussianBinomial (m n : ℕ) :
    qCarryCoeff q p m n = gaussianBinomial q (m + n) m := by
  have hu := (isUnit_qDigitWeight h hd m (m + n)).mul (isUnit_qDigitWeight h hd n (m + n))
  exact hu.isRegular.left ((weight_mul_qCarryCoeff h hd m n).trans
    (weight_mul_gaussianBinomial q p m n).symm)

include h hd in
/-- The coefficient satisfies the factorial identity defining the q-binomial
coefficient. The product formula for divided powers below needs no cancellation. -/
theorem qFactorial_mul_qCarryCoeff (m n : ℕ) :
    qFactorial q m * qFactorial q n * qCarryCoeff q p m n = qFactorial q (m + n) := by
  rw [qCarryCoeff_eq_gaussianBinomial h hd, mul_comm, ← mul_assoc,
    gaussianBinomial_add_mul_qFactorial_mul_qFactorial]

end QCrys

namespace DeltaRing.RootDatum

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A] {q : A}
  (t : RootDatum p A) (hd : t.d = qInteger q p) (hq : delta p q = 0)

include hd hq in
/-- Multiplication of normalized monomials is controlled by the carry coefficient.
No regularity assumption on the shifted q-integers enters the proof. -/
theorem qDividedPower_mul_qDividedPower (m n : ℕ) :
    t.qDividedPower q m * t.qDividedPower q n =
      qCarryCoeff q p m n * t.qDividedPower q (m + n) := by
  have hs : m + n < p ^ (m + n) := Nat.lt_pow_self hp.out.one_lt
  have hm := (Nat.le_add_right m n).trans_lt hs
  have hn := (Nat.le_add_left n m).trans_lt hs
  have hj : qInteger q p ∈ Ring.jacobson A := hd ▸ t.mem_jacobson
  have hu := (isUnit_qDigitWeight t.natCast_mem_jacobson hj m (m + n)).mul
    (isUnit_qDigitWeight t.natCast_mem_jacobson hj n (m + n))
  apply hu.isRegular.left
  dsimp only
  rw [mul_mul_mul_comm, t.weight_mul_qDividedPower_of_lt hd hm,
    t.weight_mul_qDividedPower_of_lt hd hn, t.digitProduct_mul_digitProduct hs,
    ← mul_assoc _ (qCarryCoeff q p m n), weight_mul_qCarryCoeff t.natCast_mem_jacobson hj,
    mul_assoc (qCarryProduct q p m n), t.weight_mul_qDividedPower hd]
  simp only [qCarryProduct, hd, Prism.iterate_frobenius_qInteger hq]

end DeltaRing.RootDatum

end TauCeti
