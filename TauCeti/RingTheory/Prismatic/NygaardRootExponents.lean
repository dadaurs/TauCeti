/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.Perfection
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Perfection

/-!
# Evaluation of monomials with nonnegative `p`-power denominators

A compatible family of roots evaluates all monomials of exponent
`a/p^n`. Independence of the presentation of the exponent holds in
arbitrary commutative monoids, including rings with zero divisors.
The construction gives the evaluation map before completion for the
coordinate reduction of Bhatt–Scholze, Proposition 12.8.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable (p : ℕ)

/-- Nonnegative exponents with denominator a power of `p`. -/
def exponents : AddSubmonoid ℚ where
  carrier := {x | ∃ n a : ℕ, x * (p : ℚ) ^ n = a}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, a, hx⟩ ⟨m, b, hy⟩
    refine ⟨n + m, a * p ^ m + b * p ^ n, ?_⟩
    push_cast
    rw [pow_add, ← hx, ← hy]
    ring

variable [NeZero p]

/-- The exponent of the `n`th root of a coordinate. -/
def fraction (n a : ℕ) : exponents p :=
  ⟨(a : ℚ) / (p : ℚ) ^ n, n, a,
    div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne p))⟩

theorem fraction_eq_nsmul (n a : ℕ) : fraction p n a = a • fraction p n 1 := by
  apply Subtype.ext
  change (a : ℚ) / (p : ℚ) ^ n = a • ((1 : ℕ) / (p : ℚ) ^ n)
  rw [nsmul_eq_mul, Nat.cast_one, ← mul_div_assoc, mul_one]

theorem smul_fraction (n a : ℕ) : p • fraction p (n + 1) a = fraction p n a := by
  apply Subtype.ext
  change p • ((a : ℚ) / (p : ℚ) ^ (n + 1)) = (a : ℚ) / (p : ℚ) ^ n
  rw [nsmul_eq_mul, pow_succ, ← div_div, mul_div_cancel₀]
  exact_mod_cast NeZero.ne p

theorem exists_fraction (x : exponents p) : ∃ n a : ℕ, x = fraction p n a := by
  obtain ⟨n, a, h⟩ := x.property
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  exact ⟨n, a, Subtype.ext ((eq_div_iff (pow_ne_zero n hp)).mpr h)⟩

theorem bijective_nsmul : Function.Bijective (fun x : exponents p ↦ p • x) := by
  constructor
  · intro x y h
    apply Subtype.ext
    have e : p • (x : ℚ) = p • (y : ℚ) := congrArg Subtype.val h
    rw [nsmul_eq_mul, nsmul_eq_mul] at e
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne p : (p : ℚ) ≠ 0) e
  · intro x
    obtain ⟨n, a, rfl⟩ := exists_fraction p x
    exact ⟨_, smul_fraction p n a⟩

variable {p} {T : Type*} [CommMonoid T] (u : Perfection T p)

omit [NeZero p] in
private theorem value_eq {x : ℚ} {n a m b : ℕ}
    (h : x * (p : ℚ) ^ n = a) (h' : x * (p : ℚ) ^ m = b) :
    u.val n ^ a = u.val m ^ b := by
  have hcross : p ^ m * a = p ^ n * b := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [← h, ← h']
    ring
  rw [← pow_pow_of_succ_pow_eq u.property n m, ← pow_pow_of_succ_pow_eq u.property m n,
    ← pow_mul, ← pow_mul, hcross, Nat.add_comm n m]

omit [NeZero p] in
private theorem exists_value (x : exponents p) :
    ∃ y : T, ∀ n a : ℕ, x.val * (p : ℚ) ^ n = a → y = u.val n ^ a := by
  obtain ⟨n, a, h⟩ := x.property
  exact ⟨_, fun _ _ h' ↦ value_eq u h h'⟩

/-- Evaluate a fractional power at a compatible system of roots. -/
def value (x : exponents p) : T := (exists_value u x).choose

omit [NeZero p] in
theorem value_spec (x : exponents p) (n a : ℕ) (h : x.val * (p : ℚ) ^ n = a) :
    value u x = u.val n ^ a :=
  (exists_value u x).choose_spec n a h

theorem value_fraction (n a : ℕ) : value u (fraction p n a) = u.val n ^ a :=
  value_spec u _ n a (div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne p)))

omit [NeZero p] in
theorem value_zero : value u 0 = 1 := by
  rw [value_spec u 0 0 0 (by simp), pow_zero]

omit [NeZero p] in
theorem value_add (x y : exponents p) : value u (x + y) = value u x * value u y := by
  obtain ⟨n, a, hx⟩ := x.property
  obtain ⟨m, b, hy⟩ := y.property
  have h : x.val * (p : ℚ) ^ (n + m) = ↑(a * p ^ m : ℕ) := by
    rw [pow_add, ← mul_assoc, hx]
    push_cast
    rfl
  have h' : y.val * (p : ℚ) ^ (n + m) = ↑(b * p ^ n : ℕ) := by
    rw [Nat.add_comm, pow_add, ← mul_assoc, hy]
    push_cast
    rfl
  rw [value_spec u x _ _ h, value_spec u y _ _ h', ← pow_add]
  apply value_spec
  rw [AddSubmonoid.coe_add, add_mul, h, h', Nat.cast_add]

variable {ι : Type*} [Fintype ι] (v : ι → Perfection T p)

/-- Evaluation on multivariate exponents. -/
def evaluateMonomial : Multiplicative (ι → exponents p) →* T where
  toFun m := ∏ i, value (v i) (m.toAdd i)
  map_one' := by simp [value_zero]
  map_mul' x y := by simp [value_add, Finset.prod_mul_distrib]

omit [NeZero p] in
theorem evaluateMonomial_single [DecidableEq ι] (i : ι) (t : exponents p) :
    evaluateMonomial v (Multiplicative.ofAdd (Pi.single i t)) = value (v i) t := by
  change ∏ j, value (v j) ((Pi.single i t : ι → exponents p) j) = _
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, value_zero]
  · simp

end TauCeti.Prismatic.Nygaard.Coordinate
