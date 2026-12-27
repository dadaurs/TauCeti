/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.DividedRootNygaard
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Stability of divided roots in a q-PD ideal

The operation γ on the tower of a rank-one element is a shift by one
coordinate with a unit coefficient. Consequently any ideal containing the
initial element and stable under γ contains all positive normalized powers.
No closure under δ is assumed.
-/

public section

namespace TauCeti.DeltaRing.RootDatum

open QCrys Ideal

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  (t : RootDatum p A) {q : A} (hd : t.d = qInteger q p) (hc : t.c = 0)
  (hr : IsRegular (qInteger q p))

include hd hc hr in
/-- On the rank-one tower, γ is a weighted shift. -/
theorem gamma_coord (i : ℕ) :
    gamma p q (t.coord i) =
      (t.d ^ (p ^ i - 1) - t.coeff i) * t.coord (i + 1) := by
  apply gamma_eq_of_mul_eq hr
  rw [t.delta_coord, ← add_mul, sub_add_cancel, t.frobenius_coord, hc, mul_zero,
    add_zero, ← mul_assoc, ← hd, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow i p hp.out.pos)]

include hc in
/-- The coefficient of the weighted shift is invertible even at index zero. -/
theorem isUnit_gamma_coeff (i : ℕ) : IsUnit (t.d ^ (p ^ i - 1) - t.coeff i) := by
  cases i with
  | zero => simp [hc]
  | succ i =>
    have he : 1 < p ^ (i + 1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)
    have hm := Ideal.pow_mem_of_mem _ t.mem_jacobson _ (Nat.sub_pos_of_lt he)
    rw [sub_eq_add_neg, add_comm, Ring.isUnit_add_iff_of_mem_jacobson hm]
    exact (t.isUnit_coeff_succ i).neg

variable {I : Ideal A} (hx : t.x ∈ I) (hγ : ∀ x ∈ I, gamma p q x ∈ I)

include hd hc hr hx hγ in
/-- γ-stability suffices for all the divided coordinates to stay in the ideal. -/
theorem coord_mem (i : ℕ) : t.coord i ∈ I := by
  induction i with
  | zero => rwa [coord_zero]
  | succ i ih =>
    have h := hγ _ ih
    rw [t.gamma_coord hd hc hr] at h
    exact (I.smul_mem_iff' (t.isUnit_gamma_coeff hc i).unit).mp h

/-- A nonconstant product of digits belongs to the ideal containing the coordinates. -/
theorem digitProduct_mem (hm : ∀ i, t.coord i ∈ I) {n k : ℕ} (h : n % p ^ k ≠ 0) :
    t.digitProduct n k ∈ I := by
  induction k with
  | zero => simp [Nat.mod_one] at h
  | succ k ih =>
    rw [digitProduct_succ]
    rcases (n / p ^ k % p).eq_zero_or_pos with he | he
    · rw [Nat.mod_pow_succ, he, mul_zero, add_zero] at h
      exact Ideal.mul_mem_right _ _ (ih h)
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (hm k) _ he)

include hd hc hr hx hγ in
/-- Every positive normalized power belongs to a γ-stable ideal containing `x`. -/
theorem qDividedPower_mem {n : ℕ} (hn : 0 < n) : t.qDividedPower q n ∈ I := by
  have h := isUnit_qDigitWeight t.natCast_mem_jacobson (hd ▸ t.mem_jacobson) n n
  apply (I.smul_mem_iff' h.unit).mp
  change qDigitWeight q p n n * t.qDividedPower q n ∈ I
  rw [t.weight_mul_qDividedPower hd]
  apply t.digitProduct_mem (t.coord_mem hd hc hr hx hγ)
  rwa [Nat.mod_eq_of_lt (Nat.lt_pow_self hp.out.one_lt), ← Nat.pos_iff_ne_zero]

end TauCeti.DeltaRing.RootDatum
