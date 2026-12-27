/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Prism
public import TauCeti.RingTheory.Kaehler.DeRham.PowerTorsion
public import Mathlib.RingTheory.Smooth.Flat

/-!
# Differential forms over the residue ring of a bounded prism

For a bounded prism a single exponent bounds the power torsion of all modules of
differential forms of all smooth algebras over its residue ring. This supplies the
torsion hypothesis for extending maps to completed forms in Hodge–Tate comparison.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.Prism.IsBounded

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] {P : Prism p A}

/-- The torsion bound can be chosen before the smooth algebra or degree is specified. -/
theorem exists_bound_smooth_forms (h : P.IsBounded) :
    ∃ k : ℕ, ∀ (R : Type*) [CommRing R] [Algebra (A ⧸ P.ideal) R]
      [Algebra.Smooth (A ⧸ P.ideal) R] (i m : ℕ) (ω : ⋀[R]^i Ω[R⁄(A ⧸ P.ideal)]),
      (p : R) ^ m • ω = 0 → (p : R) ^ k • ω = 0 := by
  obtain ⟨k, hk⟩ := P.isBounded_iff.mp h
  exact ⟨k, fun R _ _ _ i _ _ hx ↦
    KaehlerDeRham.pow_smul_eq_zero_of_bounded_torsion R hk i hx⟩

/-- The same conclusion under the separate assumptions of flatness and formal smoothness,
including polynomial rings with infinitely many variables. -/
theorem exists_bound_formallySmooth_forms (h : P.IsBounded) :
    ∃ k : ℕ, ∀ (R : Type*) [CommRing R] [Algebra (A ⧸ P.ideal) R]
      [Module.Flat (A ⧸ P.ideal) R] [Algebra.FormallySmooth (A ⧸ P.ideal) R]
      (i m : ℕ) (ω : ⋀[R]^i Ω[R⁄(A ⧸ P.ideal)]),
      (p : R) ^ m • ω = 0 → (p : R) ^ k • ω = 0 := by
  obtain ⟨k, hk⟩ := P.isBounded_iff.mp h
  exact ⟨k, fun R _ _ _ _ i _ _ hx ↦
    KaehlerDeRham.pow_smul_eq_zero_of_bounded_torsion R hk i hx⟩

end TauCeti.Prism.IsBounded
