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
def denominator (n k : ℕ) : A :=
  ∏ i ∈ Finset.range k, ((frobenius p A)^[i] t.d) ^ (n / p ^ (i + 1))

/-- The monomial of the first `k` base-p digits of `n`. -/
def digitProduct (n k : ℕ) : A :=
  ∏ i ∈ Finset.range k, t.coord i ^ (n / p ^ i % p)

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

end TauCeti.DeltaRing.RootDatum
