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

end DeltaRing.RootDatum

end TauCeti
