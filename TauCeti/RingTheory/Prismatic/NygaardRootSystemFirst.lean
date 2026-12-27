/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRootSystemColon
public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.Algebra.Ring.QInteger
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot

/-!
# Cyclotomic orders and the first Nygaard quotient

The identity `[p]_{x^(p^n)} = 0` controls the ramification of `x - 1` without a
domain hypothesis. Apply it in the first Nygaard quotient using only the image
of the scalar under Frobenius.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal QCrys

variable {S : Type*} [CommRing S] {p n : ℕ} [hp : Fact p.Prime]

open Polynomial in
/-- An integral cyclotomic identity, valid even in the presence of torsion. -/
theorem associated_sub_one_pow_of_qInteger_eq_zero {x : S}
    (hx : qInteger (x ^ (p ^ n)) p = 0) :
    Associated ((x - 1) ^ (p ^ (n + 1)).totient) (p : S) := by
  have he : (cyclotomic (p ^ (n + 1)) ℤ).eval₂ (algebraMap ℤ S) x = 0 := by
    rw [← aeval_def, cyclotomic_prime_pow_eq_geom_sum hp.out, map_sum]
    simpa only [map_pow, aeval_X, ← qInteger_eq_sum] using hx
  let f := AdjoinRoot.lift (algebraMap ℤ S) x he
  have h : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic (p ^ (n + 1)) ℤ)) (p ^ (n + 1)) :=
    isPrimitiveRoot_root_adjoinRoot_cyclotomic_int
  simpa only [f, map_pow, map_sub, map_one, map_natCast, AdjoinRoot.lift_root] using
    h.associated_sub_one_pow_totient_prime_pow.map f

variable {φ : S →+* S} {J : Ideal S} {x : S}

local notation "N" => fil φ J 1
local notation "π" => Ideal.Quotient.mk N

/-- The first quotient at a cyclotomic parameter for an arbitrary endomorphism. -/
theorem associated_sub_one_pow_first
    (hx : qInteger ((φ x) ^ (p ^ n)) p ∈ J) :
    Associated ((π x - 1) ^ (p ^ (n + 1)).totient) (p : S ⧸ N) := by
  apply associated_sub_one_pow_of_qInteger_eq_zero
  rw [← map_pow, ← map_qInteger, Ideal.Quotient.eq_zero_iff_mem, mem_fil_iff, pow_one,
    map_qInteger, map_pow]
  exact hx

/-- Exact order in the first quotient, written entirely in the original ring. -/
theorem pow_mem_sup_fil_one_iff
    (hx : qInteger ((φ x) ^ (p ^ n)) p ∈ J)
    (hr : IsRegular (p : S ⧸ N)) (hu : ¬IsUnit (p : S ⧸ N)) (r m : ℕ) :
    (x - 1) ^ m ∈ span {(p : S)} ^ r ⊔ N ↔ (p ^ (n + 1)).totient * r ≤ m := by
  rw [← Ideal.mem_quotient_iff_mem_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    map_natCast, Ideal.span_singleton_pow, mem_span_singleton, map_pow, map_sub, map_one]
  exact dvd_pow_iff_of_associated_pow (associated_sub_one_pow_first hx) hr hu r m

/-- The full ideal of coefficients annihilating a cyclotomic power in the first
quotient modulo `p ^ r`. -/
theorem colon_sup_fil_one
    (hx : qInteger ((φ x) ^ (p ^ n)) p ∈ J)
    (hr : IsRegular (p : S ⧸ N)) (r m : ℕ) :
    (span {(p : S)} ^ r ⊔ N).colon (span {(x - 1) ^ m}) =
      span {(x - 1) ^ ((p ^ (n + 1)).totient * r - m)} ⊔ N := by
  ext a
  rw [Ideal.mem_colon_span_singleton, mul_comm, ← Ideal.mem_quotient_iff_mem_sup,
    ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    map_natCast, Ideal.span_singleton_pow, mem_span_singleton, Ideal.map_span,
    Set.image_singleton, mem_span_singleton, map_mul, map_pow, map_pow, map_sub, map_one]
  exact dvd_pow_mul_iff_of_associated_pow (associated_sub_one_pow_first hx) hr r m _

end TauCeti.Prismatic.Nygaard
