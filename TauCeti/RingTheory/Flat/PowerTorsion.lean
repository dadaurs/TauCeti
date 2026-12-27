/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Stability
public import TauCeti.RingTheory.Flat.Ideal

/-!
# Transporting a bound on power torsion by flatness

An inclusion of annihilators of two elements of a commutative ring also holds on a flat
module. In particular a bound on power torsion is independent of the choice of flat module.
-/

public section

namespace Module.Flat

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Flat R M]

/-- Inclusions between the kernels of multiplication by scalars persist on flat modules. -/
theorem torsionBy_le_of_forall_mul_eq_zero {r s : R} (h : ∀ a : R, r * a = 0 → s * a = 0) :
    Submodule.torsionBy R M r ≤ Submodule.torsionBy R M s := by
  rw [torsionBy_eq_annihilator_smul_top, torsionBy_eq_annihilator_smul_top]
  refine Submodule.smul_mono_left fun a ha ↦ ?_
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm] at ha ⊢
  exact h a ha

/-- The same exponent bounds power torsion in every flat module. -/
theorem pow_smul_eq_zero_of_bounded_torsion {r : R} {k : ℕ}
    (h : ∀ a : R, (∃ m : ℕ, r ^ m * a = 0) → r ^ k * a = 0)
    {m : ℕ} {x : M} (hx : r ^ m • x = 0) : r ^ k • x = 0 :=
  torsionBy_le_of_forall_mul_eq_zero (M := M) (r := r ^ m) (s := r ^ k)
    (fun a ha ↦ h a ⟨m, ha⟩) hx

/-- Transfer a uniform bound at a natural number to any flat algebra and any flat
module over that algebra. -/
theorem natCast_pow_smul_eq_zero_of_bounded_torsion
    (S : Type*) [CommRing S] [Algebra R S] [Flat R S] {N : Type*} [AddCommGroup N]
    [Module S N] [Module R N] [IsScalarTower R S N] [Flat S N] {p k : ℕ}
    (h : ∀ a : R, (∃ m : ℕ, (p : R) ^ m * a = 0) → (p : R) ^ k * a = 0)
    {m : ℕ} {x : N} (hx : (p : S) ^ m • x = 0) : (p : S) ^ k • x = 0 := by
  let := Module.Flat.trans R S N
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hx ⊢
  have h' : (p : R) ^ m • x = 0 := by
    rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using
    pow_smul_eq_zero_of_bounded_torsion h h'

end Module.Flat
