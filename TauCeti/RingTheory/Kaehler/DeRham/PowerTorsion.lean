/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Flat.PowerTorsion
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Uniform torsion bounds for differential forms

Flatness of the algebra and projectivity of its differentials transport a power torsion
bound from the base ring to every exterior degree simultaneously. This includes polynomial
algebras in infinitely many variables.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

/-- Differential forms on a flat formally smooth algebra are flat over the base. -/
theorem flat_forms [Module.Flat R S] [Algebra.FormallySmooth R S] (i : ℕ) :
    Module.Flat R (⋀[S]^i Ω[S⁄R]) :=
  Module.Flat.trans R S _

/-- A single exponent works for the power torsion of every exterior power of
Kähler differentials, over a flat formally smooth algebra. -/
theorem pow_smul_eq_zero_of_bounded_torsion [Module.Flat R S] [Algebra.FormallySmooth R S]
    {p k : ℕ} (h : ∀ a : R, (∃ m : ℕ, (p : R) ^ m * a = 0) → (p : R) ^ k * a = 0)
    (i : ℕ) {m : ℕ} {x : ⋀[S]^i Ω[S⁄R]} (hx : (p : S) ^ m • x = 0) :
    (p : S) ^ k • x = 0 :=
  Module.Flat.natCast_pow_smul_eq_zero_of_bounded_torsion (N := ↥(⋀[S]^i Ω[S⁄R])) (x := x) S h hx

/-- The stabilization condition on successive kernels, simultaneously in all degrees. -/
theorem bounded_torsion_forms [Module.Flat R S] [Algebra.FormallySmooth R S]
    {p k : ℕ} (h : ∀ a : R, (∃ m : ℕ, (p : R) ^ m * a = 0) → (p : R) ^ k * a = 0)
    (i : ℕ) (x : ⋀[S]^i Ω[S⁄R]) (hx : (p : S) ^ (k + 1) • x = 0) :
    (p : S) ^ k • x = 0 :=
  pow_smul_eq_zero_of_bounded_torsion S h i hx

end TauCeti.KaehlerDeRham
