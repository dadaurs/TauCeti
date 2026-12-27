/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.Algebra.Ring.QInteger

/-!
# Polynomial root extension in the Nygaard filtration

The substitution `X ↦ X^p` admits a module retraction by keeping just the coefficients
in degrees divisible by `p`. Thus every ideal extended along it contracts to itself.
The Nygaard filtration of an extended ideal consists of ordinary powers of its source.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial QCrys

variable {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0)

local notation "F" => ((expand R p) : R[X] →+* R[X])

include hp

/-- Contraction of coefficients carries the extended ideal into the source. -/
theorem contract_mem_of_mem_map_expand {I : Ideal R[X]} {x : R[X]}
    (hx : x ∈ I.map F) : contract p x ∈ I := by
  have h : ∀ a : R[X], contract p (a * x) ∈ I := by
    change x ∈ Submodule.span R[X] (F '' (I : Set R[X])) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      intro a
      rw [AlgHom.coe_toRingHom, contract_mul_expand hp]
      exact Ideal.mul_mem_left _ _ hy
    | zero =>
      intro a
      rw [mul_zero, ← C_0, contract_C, C_0]
      exact I.zero_mem
    | add x y _ _ h₁ h₂ =>
      intro a
      rw [mul_add, contract_add hp]
      exact I.add_mem (h₁ a) (h₂ a)
    | smul a x _ h =>
      intro b
      rw [smul_eq_mul, ← mul_assoc]
      exact h _
  simpa only [one_mul] using h 1

/-- The extended ideal contracts exactly. -/
theorem comap_map_expand (I : Ideal R[X]) : (I.map F).comap F = I := by
  refine le_antisymm (fun x hx ↦ ?_) le_comap_map
  have h := contract_mem_of_mem_map_expand hp (x := F x) (I := I) hx
  rwa [AlgHom.coe_toRingHom, contract_expand p hp] at h

/-- All powers of all extended ideals, including for composite exponents `p`. -/
theorem fil_expand_map (I : Ideal R[X]) (n : ℕ) : fil F (I.map F) n = I ^ n := by
  rw [fil_def, ← Ideal.map_pow, comap_map_expand hp]

/-- The successive cyclotomic q-integers provide explicit extended ideals. -/
theorem fil_expand_qInteger (j n : ℕ) :
    fil F (span {qInteger ((X : R[X]) ^ (p ^ (j + 1))) p}) n =
      span {qInteger ((X : R[X]) ^ (p ^ j)) p ^ n} := by
  have h := fil_expand_map hp (span {qInteger ((X : R[X]) ^ (p ^ j)) p}) n
  rw [Ideal.map_span, Set.image_singleton, map_qInteger, map_pow, AlgHom.coe_toRingHom,
    expand_X, ← pow_mul, ← pow_succ', Ideal.span_singleton_pow] at h
  exact h

end TauCeti.Prismatic.Nygaard
