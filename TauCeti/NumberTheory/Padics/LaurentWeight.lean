/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Laurent weights with prime-power denominators

A finite vector of exponents in the integers with a prime inverted admits a
common power denominator. The numerator modulo that power detects whether the original
exponent vector was integral. All exponents here can have either sign.
-/

public section

namespace PadicInt

variable {p : ℕ} {ι : Type*}

local notation "L[" m "]" => Localization.Away (m : ℤ)

/-- One common denominator for a Laurent weight, with its integer numerator vector. -/
structure LaurentWeightPresentation (p : ℕ) (x : ι → Localization.Away (p : ℤ)) where
  /-- Denominator exponent. -/
  level : ℕ
  /-- Signed numerator vector. -/
  num : ι → ℤ
  /-- Clearing denominators recovers the numerator in every coordinate. -/
  spec : ∀ i, algebraMap ℤ (Localization.Away (p : ℤ)) (num i) =
    algebraMap ℤ (Localization.Away (p : ℤ)) ((p : ℤ) ^ level) * x i

namespace LaurentWeightPresentation

variable {x y : ι → L[p]}

/-- Clear the denominators of a finite vector simultaneously. -/
noncomputable def choose [Finite ι] (x : ι → L[p]) : LaurentWeightPresentation p x := by
  classical
  apply Classical.choice
  obtain ⟨⟨_, n, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (p : ℤ)) x
  choose z hz using h
  exact ⟨⟨n, z, fun i ↦ by simpa [Algebra.smul_def] using hz i⟩⟩

/-- Clear further powers of the prime. -/
@[expose] def raise (a : LaurentWeightPresentation p x) {n : ℕ} (h : a.level ≤ n) :
    LaurentWeightPresentation p x where
  level := n
  num i := (p : ℤ) ^ (n - a.level) * a.num i
  spec i := by
    rw [map_mul, a.spec, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel h]

/-- Sum two presentations at the same level. -/
@[expose] def add (a : LaurentWeightPresentation p x) (b : LaurentWeightPresentation p y)
    (h : a.level = b.level) : LaurentWeightPresentation p (x + y) where
  level := a.level
  num i := a.num i + b.num i
  spec i := by rw [map_add, a.spec, b.spec, h, Pi.add_apply, mul_add]

/-- The finite residue vector determining the character. -/
@[expose] def residue (a : LaurentWeightPresentation p x) : ι → ZMod (p ^ a.level) :=
  fun i ↦ a.num i

variable [Fact p.Prime]

/-- Uniqueness of the numerators at a fixed level. -/
theorem num_eq (a b : LaurentWeightPresentation p x) (h : a.level = b.level) :
    a.num = b.num := by
  funext i
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply IsLocalization.injective L[p] (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  rw [a.spec, b.spec, h]

/-- A presentation at a prescribed level is unique. -/
theorem eq_of_level_eq (a b : LaurentWeightPresentation p x) (h : a.level = b.level) : a = b := by
  have he := a.num_eq b h
  cases a
  cases b
  congr

/-- Vanishing of the residue vector detects integral exponents, including negative ones. -/
theorem residue_eq_zero_iff (a : LaurentWeightPresentation p x) :
    a.residue = 0 ↔ ∃ z : ι → ℤ, ∀ i, algebraMap ℤ L[p] (z i) = x i := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu : IsUnit (algebraMap ℤ L[p] ((p : ℤ) ^ a.level)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := L[p]) (p : ℤ)).pow _
  simp only [funext_iff, residue, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, fun i ↦ hu.mul_left_cancel ?_⟩
    rw [← map_mul, ← hz, a.spec]
  · rintro ⟨z, hz⟩ i
    refine ⟨z i, IsLocalization.injective L[p] (powers_le_nonZeroDivisors_of_noZeroDivisors hp) ?_⟩
    rw [map_mul, a.spec, hz]

end LaurentWeightPresentation

end PadicInt
