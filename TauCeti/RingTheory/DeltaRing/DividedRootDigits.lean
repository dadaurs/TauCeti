/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.DividedRootTower

/-!
# Factorization by base-p digits in a divided root tower

The denominators of `xⁿ` are given by the exponents in Legendre's formula.
The quotient is the product of divided coordinates raised to the digits
of `n`. The identity holds even if the denominators are zero divisors.
-/

public noncomputable section

namespace TauCeti.DeltaRing.RootDatum

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  (t : RootDatum p A)

/-- The first `k` factors of the denominator of the `n`-th power. -/
@[expose] def denominator (n k : ℕ) : A :=
  ∏ i ∈ Finset.range k, ((frobenius p A)^[i] t.d) ^ (n / p ^ (i + 1))

/-- The monomial of the first `k` base-p digits of `n`. -/
def digitProduct (n k : ℕ) : A :=
  ∏ i ∈ Finset.range k, t.coord i ^ (n / p ^ i % p)

/-- The empty digit product is the unit. -/
@[simp]
theorem digitProduct_zero (n : ℕ) : t.digitProduct n 0 = 1 := by simp [digitProduct]

/-- A single carry replaces a p-th power by the next divided coordinate. -/
theorem pow_div_coord (n i : ℕ) :
    t.coord i ^ (n / p ^ i) = t.coord i ^ (n / p ^ i % p) *
      (((frobenius p A)^[i] t.d) ^ (n / p ^ (i + 1)) *
        t.coord (i + 1) ^ (n / p ^ (i + 1))) := by
  rw [← mul_pow, ← pow_coord, ← pow_mul, ← pow_add, pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.mod_add_div]

/-- The complete factorization after `k` carries, retaining the high digits
as a power of a single divided coordinate. -/
theorem pow_eq_denominator_mul_digitProduct_mul (n k : ℕ) :
    t.x ^ n = t.denominator n k * t.digitProduct n k * t.coord k ^ (n / p ^ k) := by
  induction k with
  | zero => simp [denominator, digitProduct]
  | succ k ih =>
    rw [ih, pow_div_coord, denominator, digitProduct, denominator, digitProduct,
      Finset.prod_range_succ, Finset.prod_range_succ]
    ac_rfl

/-- Once all digits have been treated, no high power remains. -/
theorem pow_eq_denominator_mul_digitProduct {n k : ℕ} (hn : n < p ^ k) :
    t.x ^ n = t.denominator n k * t.digitProduct n k := by
  simpa only [Nat.div_eq_of_lt hn, pow_zero, mul_one] using
    t.pow_eq_denominator_mul_digitProduct_mul n k

/-- The partial denominator divides the power without any restriction on `k`. -/
theorem denominator_dvd_pow (n k : ℕ) : t.denominator n k ∣ t.x ^ n := by
  rw [pow_eq_denominator_mul_digitProduct_mul t n k, mul_assoc]
  exact dvd_mul_right _ _

variable {B : Type*} [CommRing B] [DeltaRing p B] (u : RootDatum p B)
  {f : A →+* B} (hf : IsDeltaMap p f) (hd : f t.d = u.d) (hc : f t.c = u.c)

include hf hd in
/-- The denominators commute with δ-maps. -/
theorem map_denominator (n k : ℕ) : f (t.denominator n k) = u.denominator n k := by
  have hφ : Function.Semiconj f (frobenius p A) (frobenius p B) := hf.map_frobenius
  rw [denominator, denominator, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, hφ.iterate_right i, hd]

include hf hd hc in
/-- Maps preserving the initial data preserve the digit monomials. -/
theorem map_digitProduct (hx : f t.x = u.x) (hy : f t.y = u.y) (n k : ℕ) :
    f (t.digitProduct n k) = u.digitProduct n k := by
  rw [digitProduct, digitProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, t.map_coord u hf hd hc hx hy]

private theorem add_digits_carry (m n p k : ℕ) :
    ((m + n) / p ^ k - m / p ^ k - n / p ^ k) + (m / p ^ k % p + n / p ^ k % p) =
      (m + n) / p ^ k % p +
        p * ((m + n) / p ^ (k + 1) - m / p ^ (k + 1) - n / p ^ (k + 1)) := by
  have he (i : ℕ) :
      ((m + n) / p ^ i - m / p ^ i - n / p ^ i) + (m / p ^ i + n / p ^ i) =
        (m + n) / p ^ i := by
    rw [Nat.sub_sub, Nat.sub_add_cancel Nat.div_add_div_le_add_div]
  have hd (a : ℕ) : a / p ^ k % p + p * (a / p ^ (k + 1)) = a / p ^ k := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have hp := congrArg (p * ·) (he (k + 1))
  rw [Nat.mul_add, Nat.mul_add] at hp
  have hk := he k
  have hm := hd m
  have hn := hd n
  have hs := hd (m + n)
  omega


/-- Appending the digit of order `k` adds a single factor. -/
theorem digitProduct_succ (m k : ℕ) :
    t.digitProduct m (k + 1) = t.digitProduct m k * t.coord k ^ (m / p ^ k % p) := by
  rw [digitProduct, digitProduct, Finset.prod_range_succ]

/-- The monomial at a pure p-power is the corresponding divided coordinate. -/
theorem digitProduct_pow_self (n : ℕ) : t.digitProduct (p ^ n) (n + 1) = t.coord n := by
  have h : t.digitProduct (p ^ n) n = 1 := by
    rw [digitProduct]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hd : p ∣ p ^ n / p ^ i := by
      rw [Nat.dvd_div_iff_mul_dvd (pow_dvd_pow p hi'.le), ← pow_succ]
      exact pow_dvd_pow p hi'
    rw [Nat.mod_eq_zero_of_dvd hd, pow_zero]
  rw [digitProduct_succ, h, Nat.div_self (pow_pos hp.out.pos n),
    Nat.mod_eq_of_lt hp.out.one_lt, pow_one, one_mul]

/-- Multiplication of partial digit products, retaining the outgoing carry. -/
theorem digitProduct_mul_digitProduct_with_carry (m n k : ℕ) :
    t.digitProduct m k * t.digitProduct n k =
      (∏ i ∈ Finset.range k, ((frobenius p A)^[i] t.d) ^
        ((m + n) / p ^ (i + 1) - m / p ^ (i + 1) - n / p ^ (i + 1))) *
        t.digitProduct (m + n) k * t.coord k ^ ((m + n) / p ^ k - m / p ^ k - n / p ^ k) := by
  induction k with
  | zero => simp [digitProduct]
  | succ k ih =>
    rw [digitProduct_succ, digitProduct_succ, digitProduct_succ, Finset.prod_range_succ,
      mul_mul_mul_comm, ih, mul_assoc (_ * _) (_ ^ _) (_ * _), ← pow_add, ← pow_add,
      add_digits_carry, pow_add, pow_mul, pow_coord, mul_pow]
    ring

/-- When the sum fits into `k` digits, each carry supplies one Frobenius denominator. -/
theorem digitProduct_mul_digitProduct {m n k : ℕ} (h : m + n < p ^ k) :
    t.digitProduct m k * t.digitProduct n k =
      (∏ i ∈ Finset.range k, ((frobenius p A)^[i] t.d) ^
        ((m + n) / p ^ (i + 1) - m / p ^ (i + 1) - n / p ^ (i + 1))) *
        t.digitProduct (m + n) k := by
  rw [digitProduct_mul_digitProduct_with_carry, Nat.div_eq_of_lt h, Nat.zero_sub,
    Nat.zero_sub, pow_zero, mul_one]


/-- Adding leading zero digits leaves the monomial unchanged. -/
theorem digitProduct_eq_of_le {n k l : ℕ} (hn : n < p ^ k) (hkl : k ≤ l) :
    t.digitProduct n l = t.digitProduct n k := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    have hl := hn.trans_le (Nat.pow_le_pow_right hp.out.pos h)
    rw [digitProduct_succ, Nat.div_eq_of_lt hl, Nat.zero_mod, pow_zero, mul_one, ih]

/-- Frobenius takes a digit product to the shifted product times the
orientation factor raised to the represented exponent. -/
theorem frobenius_digitProduct (n k : ℕ) :
    frobenius p A (t.digitProduct n k) =
      (t.d + p * t.c) ^ (n % p ^ k) * t.digitProduct (n * p) (k + 1) := by
  induction k with
  | zero => simp [digitProduct, Nat.mod_one]
  | succ k ih =>
    rw [digitProduct_succ, map_mul, map_pow, ih, frobenius_coord,
      mul_pow, digitProduct_succ _ (n * p) (k + 1), Nat.mod_pow_succ,
      pow_add, pow_mul, pow_succ p k, Nat.mul_div_mul_right _ _ hp.out.pos]
    exact mul_mul_mul_comm _ _ _ _

end TauCeti.DeltaRing.RootDatum
