/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.DividedRootNygaard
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

include h hd in
/-- The coefficient satisfies the factorial identity defining the q-binomial
coefficient. The product formula for divided powers below needs no cancellation. -/
theorem qFactorial_mul_qCarryCoeff (m n : ℕ) :
    qFactorial q m * qFactorial q n * qCarryCoeff q p m n = qFactorial q (m + n) := by
  have hs : m + n < p ^ (m + n) := Nat.lt_pow_self hp.out.one_lt
  have hm := (Nat.le_add_right m n).trans_lt hs
  have hn := (Nat.le_add_left n m).trans_lt hs
  rw [qFactorial_eq_prod_mul_qDigitWeight q p hm,
    qFactorial_eq_prod_mul_qDigitWeight q p hn,
    qFactorial_eq_prod_mul_qDigitWeight q p hs, mul_mul_mul_comm, mul_assoc]
  rw [weight_mul_qCarryCoeff h hd, ← mul_assoc, combine_carries]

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
