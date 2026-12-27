/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCoordinateComparison
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.Algebra.Order.Floor.Semifield

-- Unfold the weight to apply the floor division identity.
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateWeights

/-!
# Splitting the quantum factorial at multiples of p

Bhatt–Scholze, Lemma 12.6. At every multiple of `p` the next
quantum integer contributes one orientation and a Frobenius factor.
The other terms are units. Keeping the unit in the identity is
necessary for the formula for Frobenius on individual monomials.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard.Coordinate

open QCrys

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {q : R}
  {φ : R →+* R} (hq : φ q = q ^ p)
  (hunit : ∀ n : ℕ, ¬p ∣ n → IsUnit (qInteger q n))

omit [Fact p.Prime] in
include hq hunit in
theorem split_qFactorial (n : ℕ) :
    ∃ u : Rˣ, qFactorial q n = qInteger q p ^ (n / p) *
      (φ (qFactorial q (n / p)) * u) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    rw [qFactorial_succ, ← qInteger_eq_sum, hu]
    by_cases hd : p ∣ n + 1
    · have he : n + 1 = p * (n / p + 1) := by
        rw [← Nat.succ_div_of_dvd hd, Nat.mul_div_cancel' hd]
      have hi : qInteger q (n + 1) = qInteger q p * φ (qInteger q (n / p + 1)) := by
        rw [he, map_qInteger, hq, qInteger_eq_sum, qInteger_eq_sum, qInteger_eq_sum,
          geom_sum_range_mul]
      refine ⟨u, ?_⟩
      rw [Nat.succ_div_of_dvd hd, hi, qFactorial_succ, ← qInteger_eq_sum, map_mul, pow_succ]
      ac_rfl
    · obtain ⟨v, hv⟩ := hunit _ hd
      refine ⟨u * v, ?_⟩
      rw [Nat.succ_div_of_not_dvd hd, Units.val_mul, hv]
      ac_rfl

theorem scale_weight_div (i : exponents p) : weight (scale p i) / p = weight i := by
  rw [weight, weight, ← Nat.floor_div_natCast, scale_apply, mul_div_cancel_left₀]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

include hq hunit in
theorem split_qFactorial_scale (i : exponents p) :
    ∃ u : Rˣ, qFactorial q (weight (scale p i)) = qInteger q p ^ weight i *
      (φ (qFactorial q (weight i)) * u) := by
  simpa only [scale_weight_div] using split_qFactorial hq hunit (weight (scale p i))

variable [DeltaRing p R] (P : Prism p R) (d : P.Orientation)

theorem sub_one_mem_jacobson (hq : DeltaRing.frobenius p R q = q ^ p)
    (hd : d.gen = qInteger q p) : q - 1 ∈ Ring.jacobson R := by
  let ψ := DeltaRing.frobenius p R
  have hm : ψ (q - 1) ∈ Ring.jacobson R := by
    rw [map_sub, map_one, show ψ q = q ^ p from hq, ← qInteger_mul_sub_one, ← hd]
    exact Ideal.mul_mem_right _ _ (P.ideal_le_jacobson d.gen_mem)
  have he : ψ (q - 1) - (q - 1) ^ p ∈ Ring.jacobson R :=
    Ideal.mem_of_dvd _ ((DeltaRing.isFrobeniusLift_frobenius p R).dvd_sub_pow _)
      P.natCast_mem_jacobson
  apply Ring.isRadical_jacobson R
  exact ⟨p, by simpa only [sub_sub_cancel] using (Ring.jacobson R).sub_mem hm he⟩

theorem isUnit_qInteger_of_not_dvd (hq : DeltaRing.frobenius p R q = q ^ p)
    (hd : d.gen = qInteger q p) (n : ℕ) (hn : ¬p ∣ n) : IsUnit (qInteger q n) := by
  have hj := Ideal.mem_of_dvd _ (sub_one_dvd_qInteger_sub_natCast q n)
    (sub_one_mem_jacobson P d hq hd)
  have hu := Ring.isUnit_natCast_of_coprime_of_mem_jacobson P.natCast_mem_jacobson
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)
  simpa only [add_sub_cancel] using (Ring.isUnit_add_iff_of_mem_jacobson hj).mpr hu

end TauCeti.Prismatic.Nygaard.Coordinate
