/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicRootWeight
public import TauCeti.Algebra.Ring.LaurentQInteger

/-!
# Divisibility for nonintegral Laurent weights

In a complete ring the signed q-integer of a numerator prime to p is a unit
when q reduces to one and p reduces to zero. Cancelling powers of p from a
fractional coordinate then exhibits its action difference as a divisor of q₀ − 1.
-/

public noncomputable section

namespace PadicInt.AdicRoots

open Multiplicative TauCeti.QCrys

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}

theorem quotient_laurentQInteger {q : Rˣ} (h : (q : R) - 1 ∈ I) (a : ℤ) :
    Ideal.Quotient.mk I (laurentQInteger q a) = (a : R ⧸ I) := by
  have he (z : ℤ) : Ideal.Quotient.mk I (↑(q ^ z) : R) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      ← sub_one_mul_laurentQInteger, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right _ h
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih => rw [laurentQInteger_succ, map_add, ih, he, Int.cast_add, Int.cast_one]
  | pred i ih =>
    have e := congrArg (Ideal.Quotient.mk I) (laurentQInteger_succ q (-(i : ℤ) - 1))
    rw [sub_add_cancel, ih, map_add, he] at e
    rw [Int.cast_sub, Int.cast_one]
    exact eq_sub_of_add_eq e.symm

variable [IsAdicComplete I R] (u : AdicRoots p I)

theorem isUnit_laurentQInteger (n : ℕ) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    IsUnit (laurentQInteger (u.q n) a) := by
  have hj := IsAdicComplete.le_jacobson (u.levelIdeal n)
  have hp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))
  have hc := (hp.irreducible.coprime_iff_not_dvd.mpr ha).map
    (Int.castRingHom (R ⧸ u.levelIdeal n))
  have hz : (p : R ⧸ u.levelIdeal n) = 0 := by
    simpa using (Ideal.Quotient.eq_zero_iff_mem (I := u.levelIdeal n)).mpr (u.level_prime n)
  apply (isLocalHom_of_le_jacobson hj).map_nonunit
  rw [quotient_laurentQInteger (u.level_sub n)]
  simpa [hz, isCoprime_zero_left] using hc

theorem zpow_sub_dvd (n : ℕ) (a : ℤ) (ha : ¬ (p : ℤ) ^ n ∣ a) :
    (↑(u.q n ^ a) : R) - 1 ∣ (u.q 0 : R) - 1 := by
  induction n generalizing a with
  | zero => simp at ha
  | succ n ih =>
    by_cases h : (p : ℤ) ∣ a
    · obtain ⟨b, rfl⟩ := h
      rw [zpow_mul, zpow_natCast, u.step]
      apply ih
      intro hb
      exact ha (by rw [pow_succ']; exact mul_dvd_mul_left _ hb)
    · have e : u.q (n + 1) ^ (p ^ (n + 1)) = u.q 0 := by
        simpa using u.pow_change (Nat.zero_le (n + 1))
      rw [← sub_one_mul_laurentQInteger,
        ← e, Units.val_pow_eq_pow_val]
      have hd : laurentQInteger (u.q (n + 1)) a ∣ 1 := (u.isUnit_laurentQInteger _ h).dvd
      exact dvd_trans (mul_dvd_mul_left _ hd)
        (by rw [mul_one]; exact sub_one_dvd_pow_sub_one _ _)

variable [t : TopologicalSpace R] (ht : t = I.adicTopology) (hI : I.FG)
  [T2Space R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_weight_sub_dvd (x : ι → Localization.Away (p : ℤ))
    (hx : x ∉ Set.range (integralExponent p ι)) :
    ∃ i, u.weight ht hI x (ofAdd (Pi.single i 1)) - 1 ∣ (u.q 0 : R) - 1 := by
  let a := LaurentWeightPresentation.choose x
  have hn : a.residue ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := a.residue_eq_zero_iff.mp h
    exact hx ⟨z, funext fun i ↦ (integralExponent_apply p ι z i).trans (hz i)⟩
  simp only [ne_eq, funext_iff, LaurentWeightPresentation.residue, Pi.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, not_forall] at hn
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, by rw [u.weight_single ht hI a]; exact u.zpow_sub_dvd _ _ hi⟩

end PadicInt.AdicRoots
