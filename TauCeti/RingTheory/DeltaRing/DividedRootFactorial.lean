/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QFactorialDigits
public import TauCeti.RingTheory.DeltaRing.DividedRootDigits
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.LiftingTheExponent
import TauCeti.RingTheory.Polynomial.QInteger

/-!
# Normalization of divided roots by q-factorials

For the denominator `d = [p]_q`, a divided root tower determines explicit
q-divided powers of every order. At each p-power level, the factors of
indices prime to p are units and the tower provides the remaining factors.
Only the former are inverted. In particular no regularity of `φⁱ(d)` is needed.

See Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 12.5.
-/

public noncomputable section

namespace TauCeti

open QCrys

namespace QCrys

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] {q : A}

/-- The product of all residual factors in the first `k` levels of the
digit expansion of the q-factorial. -/
def qDigitWeight (q : A) (p n k : ℕ) : A :=
  ∏ i ∈ Finset.range k, qFactorialAway (q ^ p ^ i) p (n / p ^ i)

/-- The residual weight exactly complements the p-power factors in the q-factorial. -/
theorem qFactorial_eq_prod_mul_qDigitWeight (q : A) (p : ℕ) {n k : ℕ} (hn : n < p ^ k) :
    qFactorial q n =
      (∏ i ∈ Finset.range k, qInteger (q ^ p ^ i) p ^ (n / p ^ (i + 1))) *
        qDigitWeight q p n k :=
  qFactorial_eq_prod_digits q p hn

/-- The residual factors are functorial without assumptions on the parameters. -/
theorem map_qDigitWeight {B : Type*} [CommRing B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (f : F) (q : A) (p n k : ℕ) :
    f (qDigitWeight q p n k) = qDigitWeight (f q) p n k := by
  simp only [qDigitWeight, map_prod, map_qFactorialAway, map_pow]

/-- If `p` and `[p]_q` belong to the Jacobson radical, so does `q - 1`. -/
theorem sub_one_mem_jacobson_of_qInteger (h : (p : A) ∈ Ring.jacobson A)
    (hd : qInteger q p ∈ Ring.jacobson A) : q - 1 ∈ Ring.jacobson A := by
  obtain ⟨w, he⟩ := exists_qInteger_eq_natCast_mul_add_sub_one_pow p q
  apply Ring.isRadical_jacobson A
  refine ⟨p - 1, ?_⟩
  rw [he] at hd
  simpa only [add_sub_cancel_left] using
    sub_mem hd (Ideal.mul_mem_right (1 + (q - 1) * w) _ h)

/-- The residual normalization is a unit in the local situation of q-prisms. -/
theorem isUnit_qDigitWeight (h : (p : A) ∈ Ring.jacobson A)
    (hd : qInteger q p ∈ Ring.jacobson A) (n k : ℕ) : IsUnit (qDigitWeight q p n k) := by
  have hq := sub_one_mem_jacobson_of_qInteger h hd
  simp only [qDigitWeight, qFactorialAway]
  refine IsUnit.prod_iff.mpr fun i _ ↦ IsUnit.prod_iff.mpr fun j _ ↦ ?_
  split
  · exact isUnit_one
  · next hj =>
      rw [qInteger_eq_sum]
      refine isUnit_geom_sum_of_sub_one_mem_jacobson ?_
        (Ring.isUnit_natCast_of_coprime_of_mem_jacobson h (hp.out.coprime_iff_not_dvd.mpr hj))
      rw [← geom_sum_mul]
      exact Ideal.mul_mem_left _ _ hq

/-- Once the high digits vanish the weight stabilizes. -/
theorem qDigitWeight_eq_of_le {n k l : ℕ} (hn : n < p ^ k) (hkl : k ≤ l) :
    qDigitWeight q p n l = qDigitWeight q p n k := by
  unfold qDigitWeight
  refine Finset.eventually_constant_prod (fun i hi ↦ ?_) hkl
  have h := hn.trans_le (Nat.pow_le_pow_right hp.out.pos hi)
  simp [Nat.div_eq_of_lt h, qFactorialAway]

/-- Shifting the digits creates one initial block and raises q to its p-th power
in all the remaining blocks. -/
theorem qDigitWeight_mul (n k : ℕ) :
    qDigitWeight q p (n * p) (k + 1) =
      qDigitWeight (q ^ p) p n k * qFactorialAway q p (n * p) := by
  rw [qDigitWeight, qDigitWeight, Finset.prod_range_succ', pow_zero, pow_one, Nat.div_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pow_succ p i, Nat.mul_div_mul_right _ _ hp.out.pos, ← pow_mul, Nat.mul_comm p]

/-- The initial block in the shifted weight is itself a unit. -/
theorem isUnit_qFactorialAway (h : (p : A) ∈ Ring.jacobson A)
    (hd : qInteger q p ∈ Ring.jacobson A) (n : ℕ) : IsUnit (qFactorialAway q p n) := by
  simpa [qDigitWeight] using isUnit_qDigitWeight h hd n 1

end QCrys

namespace DeltaRing.RootDatum

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  (t : RootDatum p A) {q : A} (hd : t.d = qInteger q p) (hq : frobenius p A q = q ^ p)

include hd hq in
/-- For a q-oriented tower the denominator of a digit product accounts for
every factor of the q-factorial except the explicit unit. -/
theorem qFactorial_eq_denominator_mul_weight {n k : ℕ} (hn : n < p ^ k) :
    qFactorial q n = t.denominator n k * qDigitWeight q p n k := by
  rw [qFactorial_eq_prod_digits q p hn, denominator, qDigitWeight]
  have he (i : ℕ) : (frobenius p A)^[i] t.d = qInteger (q ^ p ^ i) p := by
    induction i with
    | zero => simpa using hd
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_qInteger, map_pow, hq, ← pow_mul, ← pow_succ']
  simp only [he]

/-- The canonical n-th normalized monomial, dividing only by the unit part. -/
def qDividedPower (q : A) (n : ℕ) : A :=
  Ring.inverse (qDigitWeight q p n n) * t.digitProduct n n

include hd in
/-- Restoring the unit part recovers the digit monomial. -/
theorem weight_mul_qDividedPower (n : ℕ) :
    qDigitWeight q p n n * t.qDividedPower q n = t.digitProduct n n := by
  exact Ring.mul_inverse_cancel_left _ _ (isUnit_qDigitWeight t.natCast_mem_jacobson
    (hd ▸ t.mem_jacobson) n n)

include hd hq in
/-- The q-divided powers clear the full q-factorial, even over rings with torsion. -/
theorem qFactorial_mul_qDividedPower (n : ℕ) :
    qFactorial q n * t.qDividedPower q n = t.x ^ n := by
  have hn : n < p ^ n := Nat.lt_pow_self hp.out.one_lt
  rw [t.qFactorial_eq_denominator_mul_weight hd hq hn, mul_assoc,
    t.weight_mul_qDividedPower hd, ← t.pow_eq_denominator_mul_digitProduct hn]

variable {B : Type*} [CommRing B] [DeltaRing p B] (u : RootDatum p B)
  {f : A →+* B} (hf : IsDeltaMap p f)

include hd hf in
/-- Preservation of q-divided powers does not require cancelling q-factorials. -/
theorem map_qDividedPower (hd' : f t.d = u.d) (hc : f t.c = u.c)
    (hx : f t.x = u.x) (hy : f t.y = u.y) (n : ℕ) :
    f (t.qDividedPower q n) = u.qDividedPower (f q) n := by
  have hu : u.d = qInteger (f q) p := by rw [← hd', hd, map_qInteger]
  apply (isUnit_qDigitWeight u.natCast_mem_jacobson (hu ▸ u.mem_jacobson) n n).isRegular.left
  dsimp only
  rw [u.weight_mul_qDividedPower hu, ← map_qDigitWeight f, ← map_mul,
    t.weight_mul_qDividedPower hd, t.map_digitProduct u hf hd' hc hx hy]

include hd in
/-- Any sufficiently long choice of digits represents the same normalized power. -/
theorem weight_mul_qDividedPower_of_lt {n k : ℕ} (hn : n < p ^ k) :
    qDigitWeight q p n k * t.qDividedPower q n = t.digitProduct n k := by
  have h : n < p ^ n := Nat.lt_pow_self hp.out.one_lt
  rcases le_total n k with hl | hl
  · rw [qDigitWeight_eq_of_le h hl, t.digitProduct_eq_of_le h hl, t.weight_mul_qDividedPower hd]
  · rw [← qDigitWeight_eq_of_le hn hl, ← t.digitProduct_eq_of_le hn hl,
      t.weight_mul_qDividedPower hd]

include hd hq in
/-- The exact coefficient in the Frobenius formula for normalized powers.
The only cancellation uses the prime-to-p part of the q-factorial. -/
theorem frobenius_qDividedPower (hc : t.c = 0) (n : ℕ) :
    frobenius p A (t.qDividedPower q n) = t.d ^ n *
      (qFactorialAway q p (n * p) * t.qDividedPower q (n * p)) := by
  have hn : n < p ^ n := Nat.lt_pow_self hp.out.one_lt
  have hn' : n * p < p ^ (n + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_right hn hp.out.pos
  have hu := isUnit_qDigitWeight t.natCast_mem_jacobson (hd ▸ t.mem_jacobson) n n
  apply (hu.map (frobenius p A)).isRegular.left
  dsimp only
  rw [← map_mul, t.weight_mul_qDividedPower hd, t.frobenius_digitProduct,
    hc, mul_zero, add_zero, Nat.mod_eq_of_lt hn, ← t.weight_mul_qDividedPower_of_lt hd hn',
    qDigitWeight_mul, map_qDigitWeight, hq]
  ac_rfl

end DeltaRing.RootDatum

end TauCeti
