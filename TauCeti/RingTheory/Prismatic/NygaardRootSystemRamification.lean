/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Ramification in a torsion-free cyclotomic coefficient algebra

We measure the powers of a cyclotomic parameter in a possibly nonreduced target. Only
regularity of the residue prime and its failure to be invertible are required. The result
applies in particular when that target is the first Nygaard quotient of a root model.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {S : Type*} [CommRing S]

/-- Sharp order of a parameter whose power is associated to a regular nonunit. -/
theorem dvd_pow_iff_of_associated_pow {x y : S} {e : ℕ} (h : Associated (x ^ e) y)
    (hy : IsRegular y) (hn : ¬IsUnit y) (r m : ℕ) :
    y ^ r ∣ x ^ m ↔ e * r ≤ m := by
  have ht : Associated (x ^ (e * r)) (y ^ r) := by rw [pow_mul]; exact h.pow_pow
  refine ⟨fun hd ↦ le_of_not_gt fun hlt ↦ hn (h.isUnit_iff.mp ?_),
    fun hle ↦ ht.symm.dvd.trans (pow_dvd_pow x hle)⟩
  have hx : IsUnit x := by
    obtain ⟨a, ha⟩ := (pow_dvd_pow x hlt).trans ht.dvd
    obtain ⟨b, hb⟩ := hd
    apply isUnit_iff_dvd_one.mpr
    refine ⟨b * a, (hy.pow r).left ?_⟩
    change y ^ r * 1 = y ^ r * (x * (b * a))
    rw [mul_one]
    calc
      y ^ r = x ^ (m + 1) * a := ha
      _ = y ^ r * (x * (b * a)) := by rw [pow_succ, hb]; ac_rfl
  exact hx.pow _

variable {R : Type*} [CommRing R] [IsDomain R] {p n : ℕ} [Fact p.Prime]

/-- The exact `p`-adic order after any ring map into a `p`-torsion-free algebra.
The target may have zero divisors. -/
theorem cyclotomic_pow_dvd_iff (f : R →+* S) (hp : IsRegular (p : S))
    (hu : ¬IsUnit (p : S)) {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) (r m : ℕ) :
    (p : S) ^ r ∣ (f ζ - 1) ^ m ↔ (p ^ (n + 1)).totient * r ≤ m := by
  apply dvd_pow_iff_of_associated_pow _ hp hu
  simpa using hζ.associated_sub_one_pow_totient_prime_pow.map f

/-- The nilpotency index in every nontrivial reduction modulo a power of `p`. -/
theorem cyclotomic_pow_mod_eq_zero_iff (f : R →+* S) (hp : IsRegular (p : S))
    (hu : ¬IsUnit (p : S)) {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) (r m : ℕ) :
    (Ideal.Quotient.mk (span {(p : S)} ^ r) (f ζ - 1)) ^ m = 0 ↔
      (p ^ (n + 1)).totient * r ≤ m := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    mem_span_singleton, cyclotomic_pow_dvd_iff f hp hu hζ]

end TauCeti.Prismatic.Nygaard
