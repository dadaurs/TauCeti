/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.WeightCharacter
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.SplitWeights

/-!
# Continuous representations attached to fractional torus weights

Reduce a p-adic lattice vector at the denominator of the weight and let the resulting
character act by scalars. These actions model the monomial summands in a toric tower.
-/

public section

namespace TopRep

open PadicInt Multiplicative CategoryTheory

universe u v w

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type v} [Fintype ι]
  {R : Type u} [CommRing R] [TopologicalSpace R] {ζ : R}
  (M : Type (max v w)) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul R M]

/-- The scalar action attached to a finite-level weight vector. -/
noncomputable abbrev padicWeight (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n)) :
    TopRep.{max v w} R (Multiplicative (ι → ℤ_[p])) :=
  TopRep.of (X := M) ⟨{
    toFun := fun g ↦ weightCharacter hζ w g • ContinuousLinearMap.id R M
    map_one' := by simp; rfl
    map_mul' := fun g h ↦ by
      ext x
      change weightCharacter hζ w (g * h) • x =
        weightCharacter hζ w g • weightCharacter hζ w h • x
      rw [map_mul, mul_smul] }⟩

/-- The action on the weight space is the scalar character action. -/
theorem padicWeight_apply (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n))
    (g : Multiplicative (ι → ℤ_[p])) (x : M) :
    (padicWeight M hζ w).ρ g x = weightCharacter hζ w g • x := (rfl)

/-- Joint continuity with no discreteness assumption on the coefficients. -/
theorem continuous_padicWeight (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n)) :
    Continuous fun q : Multiplicative (ι → ℤ_[p]) × M ↦ (padicWeight M hζ w).ρ q.1 q.2 :=
  ((weightCharacter hζ w).continuous.comp continuous_fst).smul continuous_snd

/-- The generator in the chosen direction acts by the indicated power of the root. -/
theorem padicWeight_single [DecidableEq ι] (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n))
    (i : ι) (x : M) :
    (padicWeight M hζ w).ρ (ofAdd (Pi.single i 1)) x = ζ ^ (w i).val • x := by
  rw [padicWeight_apply, weightCharacter_single]

/-- A nonintegral weight space has a direction acting by a nontrivial root of
prime-power order. -/
theorem padicWeight_nontrivial (hζ : IsPrimitiveRoot ζ (p ^ n))
    {w : ι → ZMod (p ^ n)} (hw : w ≠ 0) :
    ∃ (g : Multiplicative (ι → ℤ_[p])) (r : R) (m : ℕ), (∀ z, Commute g z) ∧
      (∀ x, (padicWeight M hζ.pow_eq_one w).ρ g x = r • x) ∧ r ^ (p ^ m) = 1 ∧ r ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ := exists_weightCharacter_single_ne_one hζ hw
  let g : Multiplicative (ι → ℤ_[p]) := ofAdd (Pi.single i 1)
  exact ⟨g, weightCharacter hζ.pow_eq_one w g, n, fun z ↦ mul_comm g z,
    padicWeight_apply M _ _ g, weightCharacter_pow _ _ _, hi⟩

/-- A single nonintegral character space has cohomology killed by the chosen
primitive root of prime order minus one, independently of the level. -/
theorem padicWeight_annihilated [IsDomain R] {ξ : R} (hξ : IsPrimitiveRoot ξ p)
    (hζ : IsPrimitiveRoot ζ (p ^ n)) {w : ι → ZMod (p ^ n)} (hw : w ≠ 0)
    (i : ℕ) (x : continuousCohomology i (padicWeight M hζ.pow_eq_one w)) :
    (ξ - 1) • x = 0 := by
  obtain ⟨g, r, m, hg, hy, hpow, hne⟩ := padicWeight_nontrivial M hζ hw
  exact TauCeti.ContinuousCohomology.annihilated_of_central_scalar hg hy
    (hξ.sub_one_dvd_sub_one_of_prime_pow (Fact.out : p.Prime) hpow hne) i x

end TopRep
