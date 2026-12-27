/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicSubsum
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedPadicWeights

/-!
# The integral part of a completed family of torus weights

The integral indices are precisely the indices with zero residue vector at their
chosen denominator. The lattice acts trivially on their completed sum. Restriction
to these indices and extension by zero give quasi-isomorphisms on the principal
décalage of continuous cochains.
-/

public section

namespace TopRep

open CategoryTheory DirectSum

variable {p : ℕ} [Fact p.Prime] {ι J : Type} [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {d : J → ℕ} {ζ : J → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ d j)) (w : ∀ j, ι → ZMod (p ^ d j))
  [IsAdicComplete (Ideal.span {(p : R)}) R]

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- A zero weight gives the trivial scalar action. -/
theorem padicWeight_zero_apply {n : ℕ} {r : R} (hr : r ^ (p ^ n) = 1)
    (g : Multiplicative (ι → ℤ_[p])) (x : R) :
    (padicWeight R hr (0 : ι → ZMod (p ^ n))).ρ g x = x := by
  rw [padicWeight_apply, PadicInt.weightCharacter_apply]
  simp

/-- The action on the integral part of an arbitrary completed weight family is trivial. -/
theorem integralPadicWeights_action (g : Multiplicative (ι → ℤ_[p]))
    (x : (completedPadicWeights hR (fun j : {j // w j = 0} ↦ hζ j)
      (fun j ↦ w j)).V) :
    (completedPadicWeights hR (fun j : {j // w j = 0} ↦ hζ j)
      (fun j ↦ w j)).ρ g x = x := by
  let Y := fun j : {j // w j = 0} ↦ padicWeight R (hζ j).pow_eq_one (w j)
  apply adicCoord_ext (Ideal.span {(p : R)}) (fun j ↦ (Y j).V)
  intro j
  refine (adicCoord_action _ hR Y g x j).trans ?_
  suffices h : ∀ y : R, (padicWeight R (hζ j).pow_eq_one (w j)).ρ g y = y from h _
  intro y
  simpa only [j.property] using padicWeight_zero_apply (hζ j).pow_eq_one g y

variable [IsDomain R] [CharZero R] [T2Space R] [DecidableEq J] {ξ : R}

/-- The integral inclusion and projection become quasi-isomorphisms after décalage.
The weights at each level are arbitrary, including repetitions and zero weights. -/
theorem quasiIso_integralPadicWeights (hξ : IsPrimitiveRoot ξ p) :
    QuasiIso (continuousDecalageMap
      (continuous_completedPadicWeights hR (fun j : {j // w j = 0} ↦ hζ j) (fun j ↦ w j))
      (continuous_completedPadicWeights hR hζ w)
      (completedPadicWeights_regular hR (fun j : {j // w j = 0} ↦ hζ j) (fun j ↦ w j) hξ)
      (completedPadicWeights_regular hR hζ w hξ)
      (adicSubsumInclusion _ hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))
        (fun j ↦ w j = 0))) ∧
    QuasiIso (continuousDecalageMap
      (continuous_completedPadicWeights hR hζ w)
      (continuous_completedPadicWeights hR (fun j : {j // w j = 0} ↦ hζ j) (fun j ↦ w j))
      (completedPadicWeights_regular hR hζ w hξ)
      (completedPadicWeights_regular hR (fun j : {j // w j = 0} ↦ hζ j) (fun j ↦ w j) hξ)
      (adicSubsumProjection _ hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))
        (fun j ↦ w j = 0))) := by
  let Y := fun j ↦ padicWeight R (hζ j).pow_eq_one (w j)
  exact quasiIso_continuousDecalageMap_of_split _ _ _ _
    (continuous_completedPadicWeights hR (fun j : {j // w j ≠ 0} ↦ hζ j) (fun j ↦ w j))
    (completedPadicWeights_regular hR (fun j : {j // w j ≠ 0} ↦ hζ j) (fun j ↦ w j) hξ)
    (adicSubsumInclusion _ hR Y (fun j ↦ w j = 0))
    (adicSubsumProjection _ hR Y (fun j ↦ w j = 0))
    (adicSubsumProjection _ hR Y (fun j ↦ w j ≠ 0))
    (adicSubsumInclusion _ hR Y (fun j ↦ w j ≠ 0))
    (adicSubsumProjection_inclusion _ hR Y _) (adicSubsum_decomposition _ hR Y _)
    (acyclic_completedPadicWeights hR (fun j : {j // w j ≠ 0} ↦ hζ j) (fun j ↦ w j) hξ
      (fun j ↦ j.property))

end TopRep
