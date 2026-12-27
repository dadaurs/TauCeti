/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LaurentWeightCharacter
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

/-!
# Lattice action on the Laurent root tower

The Laurent group algebra with exponents in the integers with a prime inverted
carries an action of the p-adic lattice through the compatible root characters.
Integral monomials are fixed, and a coordinate generator multiplies its level-n
root monomial by the level-n root of unity.
-/

public noncomputable section

namespace PadicInt

open Multiplicative AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
  {R : Type*} [CommRing R] [TopologicalSpace R] {ζ : ℕ → R}
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)

local notation "L[" m "]" => Localization.Away (m : ℤ)
local notation "A[" R "," p "," ι "]" => AddMonoidAlgebra R (ι → L[p])

/-- Evaluate all Laurent characters at a single lattice vector. -/
def laurentEvaluation (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (hc : ∀ n, ζ (n + 1) ^ p = ζ n) (g : Multiplicative (ι → ℤ_[p])) :
    Multiplicative (ι → L[p]) →* R where
  toFun x := laurentWeightCharacter hζ x.toAdd g
  map_one' := laurentWeightCharacter_zero hζ g
  map_mul' x y := laurentWeightCharacter_add hζ hc x.toAdd y.toAdd g

/-- The action by algebra endomorphisms on the Laurent root tower. -/
def laurentAction (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n) :
    Multiplicative (ι → ℤ_[p]) →* (A[R,p,ι] →ₐ[R] A[R,p,ι]) where
  toFun g := charTwistAlgHom (laurentEvaluation hζ hc g)
  map_one' := by
    have h : laurentEvaluation (ι := ι) hζ hc 1 = 1 :=
      MonoidHom.ext fun x ↦ map_one (laurentWeightCharacter hζ x.toAdd)
    rw [h]
    exact charTwistAlgHom_one
  map_mul' g h := by
    have e : laurentEvaluation hζ hc (g * h) =
        laurentEvaluation hζ hc g * laurentEvaluation hζ hc h :=
      MonoidHom.ext fun x ↦ map_mul (laurentWeightCharacter hζ x.toAdd) g h
    rw [e]
    exact (charTwistAlgHom_comp _ _).symm

theorem laurentEvaluation_apply (g : Multiplicative (ι → ℤ_[p])) (x : ι → L[p]) :
    laurentEvaluation hζ hc g (ofAdd x) = laurentWeightCharacter hζ x g := (rfl)

theorem laurentAction_apply (g : Multiplicative (ι → ℤ_[p])) :
    laurentAction hζ hc g = charTwistAlgHom (laurentEvaluation hζ hc g) := (rfl)

/-- Formula on a single Laurent monomial. -/
theorem laurentAction_single (g : Multiplicative (ι → ℤ_[p])) (x : ι → L[p]) (r : R) :
    laurentAction hζ hc g (single x r) = single x (laurentWeightCharacter hζ x g * r) :=
  charTwistAlgHom_single (laurentEvaluation hζ hc g) x r

/-- Coefficients transform diagonally. -/
theorem coeff_laurentAction (g : Multiplicative (ι → ℤ_[p])) (f : A[R,p,ι]) (x : ι → L[p]) :
    (laurentAction hζ hc g f).coeff x = laurentWeightCharacter hζ x g * f.coeff x :=
  coeff_charTwistAlgHom (laurentEvaluation hζ hc g) f x

/-- Integral monomials are fixed. -/
theorem laurentAction_integral (g : Multiplicative (ι → ℤ_[p])) (z : ι → ℤ) (r : R) :
    laurentAction hζ hc g (single (fun i ↦ algebraMap ℤ L[p] (z i)) r) =
      single (fun i ↦ algebraMap ℤ L[p] (z i)) r := by
  rw [laurentAction_single, laurentWeightCharacter_integral, one_mul]

/-- A lattice element acts by an algebra automorphism with the opposite translation
as its inverse. -/
def laurentActionEquiv (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (hc : ∀ n, ζ (n + 1) ^ p = ζ n) (g : Multiplicative (ι → ℤ_[p])) :
    A[R,p,ι] ≃ₐ[R] A[R,p,ι] :=
  AlgEquiv.ofAlgHom (laurentAction hζ hc g) (laurentAction hζ hc g⁻¹)
    (show laurentAction hζ hc g * laurentAction hζ hc g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel,
      map_one])
    (show laurentAction hζ hc g⁻¹ * laurentAction hζ hc g = 1 by rw [← map_mul, inv_mul_cancel,
      map_one])

/-- The invariants of the Laurent root tower are exactly the polynomials supported
on integral exponents. -/
theorem laurentAction_fixed_iff [IsDomain R] (f : A[R,p,ι]) :
    (∀ g, laurentAction hζ hc g f = f) ↔
      ∀ x, f.coeff x ≠ 0 → ∃ z : ι → ℤ, ∀ i, algebraMap ℤ L[p] (z i) = x i := by
  constructor
  · intro hf x hx
    apply (laurentWeightCharacter_trivial_iff hζ x).mp
    intro g
    apply mul_right_cancel₀ hx
    rw [← coeff_laurentAction hζ hc, hf, one_mul]
  · intro hf g
    ext x
    rw [coeff_laurentAction]
    by_cases hx : f.coeff x = 0
    · rw [hx, mul_zero]
    rw [(laurentWeightCharacter_trivial_iff hζ x).mpr (hf x hx) g, one_mul]

variable [DecidableEq ι]

/-- The exponent vector of a chosen coordinate raised to the reciprocal of `pⁿ`. -/
def rootExponent (p : ℕ) (i : ι) (n : ℕ) : ι → L[p] :=
  Pi.single i (IsLocalization.Away.invSelf (p : ℤ) ^ n)

omit [Fact p.Prime] [Fintype ι] in
theorem rootExponent_spec (i j : ι) (n : ℕ) :
    algebraMap ℤ L[p] ((Pi.single i 1 : ι → ℤ) j) =
      algebraMap ℤ L[p] ((p : ℤ) ^ n) * rootExponent p i n j := by
  by_cases h : j = i
  · subst j
    simp only [rootExponent, Pi.single_eq_same, map_one, map_pow, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow]
  · simp [rootExponent, Pi.single_eq_of_ne h]

omit [Fact p.Prime] [Fintype ι] in
theorem rootExponent_succ (i : ι) (n : ℕ) :
    p • rootExponent p i (n + 1) = rootExponent p i n := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [rootExponent, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, pow_succ',
      ← mul_assoc]
    have he := IsLocalization.Away.mul_invSelf (S := L[p]) (p : ℤ)
    rw [map_natCast] at he
    rw [he, one_mul]
  · simp [rootExponent, Pi.single_eq_of_ne h]

omit [Fact p.Prime] [Fintype ι] [TopologicalSpace R] in
/-- Consecutive root monomials in the tower are related by the power map. -/
theorem rootMonomial_pow (i : ι) (n : ℕ) :
    (single (rootExponent p i (n + 1)) (1 : R)) ^ p = single (rootExponent p i n) 1 := by
  rw [single_pow, rootExponent_succ, one_pow]

/-- A coordinate generator acts by the chosen root at every level, including level zero. -/
theorem laurentAction_root (i : ι) (n : ℕ) :
    laurentAction hζ hc (ofAdd (Pi.single i 1)) (single (rootExponent p i n) 1) =
      single (rootExponent p i n) (ζ n) := by
  rw [laurentAction_single,
    laurentWeightCharacter_single hζ hc _ n _ (fun j ↦ rootExponent_spec i j n) i,
    Pi.single_eq_same, mul_one]
  congr 1
  simpa only [Nat.cast_one, Int.cast_one, pow_one, AddChar.zmodChar_apply] using
    AddChar.zmodChar_apply' (hζ n).pow_eq_one 1

/-- A different generator fixes the root monomial. -/
theorem laurentAction_root_of_ne {i j : ι} (hji : j ≠ i) (n : ℕ) :
    laurentAction hζ hc (ofAdd (Pi.single j 1)) (single (rootExponent p i n) 1) =
      single (rootExponent p i n) 1 := by
  rw [laurentAction_single,
    laurentWeightCharacter_single hζ hc _ n _ (fun j ↦ rootExponent_spec i j n) j,
    Pi.single_eq_of_ne hji]
  simp

end PadicInt
