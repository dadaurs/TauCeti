/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRootExponents
public import TauCeti.RingTheory.Prismatic.NygaardPowerComparison
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring

-- Use the rational representatives of monomial exponents.
import all TauCeti.RingTheory.Prismatic.NygaardRootExponents

/-!
# The one-coordinate cutoff for divided Frobenius

Multiplication by `p` carries the indices of floor at most `n` onto
the indices strictly below `p(n+1)`. Thus the target cutoff retains
the fractional indices in the last block.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {p : ℕ} [NeZero p]

/-- The permutation of monomial exponents induced by Frobenius. -/
def scale (p : ℕ) [NeZero p] : exponents p ≃ exponents p :=
  Equiv.ofBijective _ (bijective_nsmul p)

/-- The integral weight of a monomial. -/
def weight (i : exponents p) : ℕ := ⌊(i : ℚ)⌋₊

theorem scale_apply (i : exponents p) : (scale p i : ℚ) = (p : ℚ) * (i : ℚ) :=
  nsmul_eq_mul p (i : ℚ)

theorem weight_le_iff (i : exponents p) (n : ℕ) :
    weight i ≤ n ↔ (scale p i : ℚ) < p * ((n : ℚ) + 1) := by
  rw [scale_apply, mul_lt_mul_iff_right₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)),
    weight, ← Nat.lt_succ_iff, Nat.floor_lt' (Nat.succ_ne_zero _), Nat.cast_succ]

theorem nonneg (i : exponents p) : 0 ≤ (i : ℚ) := by
  obtain ⟨n, a, rfl⟩ := exists_fraction p i
  change 0 ≤ (a : ℚ) / (p : ℚ) ^ n
  exact div_nonneg (Nat.cast_nonneg a) (pow_nonneg (Nat.cast_nonneg p) n)

/-- Write an exponent as its nonnegative fractional part plus its integral weight. -/
theorem exists_remainder (i : exponents p) :
    ∃ j : exponents p, weight j = 0 ∧ j + weight i • fraction p 0 1 = i := by
  have hl : (weight i : ℚ) ≤ (i : ℚ) := Nat.floor_le (nonneg i)
  have hu : (i : ℚ) < (weight i : ℚ) + 1 := Nat.lt_floor_add_one _
  have hm : (i : ℚ) - weight i ∈ exponents p := by
    obtain ⟨n, a, ha⟩ := i.property
    have he : weight i * p ^ n ≤ a := by
      have hh := mul_le_mul_of_nonneg_right hl (pow_nonneg (Nat.cast_nonneg p) n)
      rw [ha] at hh
      exact_mod_cast hh
    refine ⟨n, a - weight i * p ^ n, ?_⟩
    rw [sub_mul, ha, Nat.cast_sub he, Nat.cast_mul, Nat.cast_pow]
  refine ⟨⟨_, hm⟩, ?_, ?_⟩
  · exact Nat.lt_one_iff.mp
      ((Nat.floor_lt_one (sub_nonneg.mpr hl)).mpr
        (sub_lt_iff_lt_add'.mpr hu))
  · apply Subtype.ext
    change (i : ℚ) - weight i + weight i • ((1 : ℕ) / (p : ℚ) ^ 0) = (i : ℚ)
    rw [pow_zero, Nat.cast_one, div_one, nsmul_eq_mul, mul_one, sub_add_cancel]

variable {A : Type*} [CommRing A] (ψ : A →+* A) (d : A) (u : exponents p → A)

local notation "V" => twist ψ (A ⧸ span (singleton d))

/-- The indicated summands in the twisted reduction. -/
def cutoff (n : ℕ) : Submodule A V :=
  Submodule.span A (Set.range (fun i : {i : exponents p // (i : ℚ) < p * ((n : ℚ) + 1)} ↦
    (show V from Ideal.Quotient.mk (span {d}) (u i))))

theorem weightSpan_eq_cutoff (n : ℕ) :
    weightSpan ψ d weight (fun i ↦ u (scale p i)) n = cutoff ψ d u n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨scale p i, (weight_le_iff _ _).mp i.property⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨j, rfl⟩ := (scale p).surjective i
    exact Submodule.subset_span ⟨⟨j, (weight_le_iff _ _).mpr hi⟩, rfl⟩

end TauCeti.Prismatic.Nygaard.Coordinate
