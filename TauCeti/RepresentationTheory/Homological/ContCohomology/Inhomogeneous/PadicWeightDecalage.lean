/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.PadicWeight

/-!
# Integral comparison for p-adic lattice actions

A completed sum of nonzero fractional weights with arbitrary denominators contributes
nothing to the principal décalage by a primitive root of prime order minus one. Both
directions of the integral comparison are induced by coefficient maps.
-/

public section

namespace TopRep

open CategoryTheory ComplexShape CochainComplex

universe u v w

variable {p : ℕ} [Fact p.Prime] {ι : Type v} [Fintype ι]
  {R : Type u} [CommRing R] [TopologicalSpace R] [IsDomain R] {ξ : R}
  {J : Type*} {d : J → ℕ} {ζ : J → R}
  {M : J → Type (max v w)} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
  [∀ j, TopologicalSpace (M j)] [∀ j, IsTopologicalAddGroup (M j)]
  [∀ j, ContinuousSMul R (M j)] [∀ j, T2Space (M j)]
  {A B X : TopRep.{max v w} R (Multiplicative (ι → ℤ_[p]))}
  (hξ : IsPrimitiveRoot ξ p)
  (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ d j)) (w : ∀ j, ι → ZMod (p ^ d j))
  (hw : ∀ j, w j ≠ 0) {π : ∀ j, X ⟶ padicWeight (M j) (hζ j).pow_eq_one (w j)}
  (h : IsAdicSum (p : R) π) (hr : ∀ j, IsSMulRegular (M j) (p : R))

include hξ hw h hr

/-- The uniform integral annihilator for a completed family of nonzero fractional weights. -/
theorem padicWeights_annihilated (i : ℕ) (x : continuousCohomology i X) : (ξ - 1) • x = 0 :=
  h.annihilated_of_prime_power_weights hr
    (fun j ↦ continuous_padicWeight (M j) _ (w j)) (Fact.out : p.Prime) hξ dvd_rfl
    (fun j ↦ padicWeight_nontrivial (M j) (hζ j) (hw j)) i x

/-- For a representation split into an integral summand and a completed family of
nonzero fractional weights, décalage keeps the integral summand. No common upper bound
on the denominator exponents `d j` is needed. -/
theorem quasiIso_continuousDecalageMap_padicWeights
    (hA : Continuous fun q : Multiplicative (ι → ℤ_[p]) × A.V ↦ A.ρ q.1 q.2)
    (hB : Continuous fun q : Multiplicative (ι → ℤ_[p]) × B.V ↦ B.ρ q.1 q.2)
    (ha : IsSMulRegular A.V (ξ - 1)) (hb : IsSMulRegular B.V (ξ - 1))
    (u : A ⟶ B) (v : B ⟶ A) (s : B ⟶ X) (t : X ⟶ B)
    (hu : ∀ x, v.hom (u.hom x) = x)
    (hv : ∀ y, u.hom (v.hom y) + t.hom (s.hom y) = y) :
    QuasiIso (continuousDecalageMap hA hB ha hb u) ∧
      QuasiIso (continuousDecalageMap hB hA hb ha v) :=
  quasiIso_continuousDecalageMap_of_prime_power_weights hA hB (Fact.out : p.Prime) hξ h hr
    (fun j ↦ continuous_padicWeight (M j) _ (w j))
    (fun j ↦ padicWeight_nontrivial (M j) (hζ j) (hw j)) ha hb u v s t hu hv

end TopRep
