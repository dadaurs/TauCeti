/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.OrdinaryCohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.PadicLattice

/-!
# Continuous cohomology of p-adic lattices through degree two

For complete Hausdorff nonarchimedean p-adic coefficients, the restriction
chain map gives an isomorphism from Mathlib's continuous cohomology to
ordinary lattice cohomology. No compactness of the coefficient module is
required. The comparison forgets the topology of continuous cohomology.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open CategoryTheory HomologicalComplex TopRep

universe u

variable {k ι : Type u} [CommRing k] [TopologicalSpace k] [Finite ι]
  {p : ℕ} [Fact p.Prime]
  {M : Type u} [AddCommGroup M] [Module k M] [UniformSpace M] [IsUniformAddGroup M]
  [CompleteSpace M] [NonarchimedeanAddGroup M] [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]
  [ContinuousSMul k M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  [SMulCommClass (Multiplicative (ι → ℤ_[p])) k M]
  {A : Rep k (Multiplicative (ι → ℤ))}
  (e : M ≃ₗ[k] A) (he : ∀ g m, e (padicLatticeCast p ι g • m) = A.ρ g (e m))

local notation "D" => Multiplicative (ι → ℤ)
local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "φ" => padicLatticeCast p ι
local notation "r" => ordinaryRestriction φ e he
local notation "X" => ofContinuousModule k Γ M
local notation "hX" => continuous_ofContinuousModule_ρ k Γ M

theorem ordinaryRestriction_quasiIsoAt_of_complete (n : ℕ) (hn : n ≤ 2) :
    QuasiIsoAt r n :=
  ordinaryRestriction_quasiIsoAt_of_le_two (hasCompactProPCover_of_complete Γ M p) e he n hn

theorem isIso_padicRestriction (n : ℕ) (hn : n ≤ 2) :
    IsIso (toOrdinaryCohomology X A φ e.toLinearMap he hX n) :=
  (isIso_toOrdinaryCohomology_iff X A φ e.toLinearMap he hX n).mpr
    (ordinaryRestriction_quasiIsoAt_of_complete e he n hn)

/-- The low-degree continuous comparison with the integer lattice, as a module isomorphism. -/
def padicRestrictionIso (n : ℕ) (hn : n ≤ 2) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) ≅
      groupCohomology A n :=
  letI := isIso_padicRestriction e he n hn
  asIso (toOrdinaryCohomology X A φ e.toLinearMap he hX n)

theorem padicRestrictionIso_hom (n : ℕ) (hn : n ≤ 2) :
    (padicRestrictionIso e he n hn).hom =
      toOrdinaryCohomology X A φ e.toLinearMap he hX n := (rfl)

@[reassoc]
theorem padicRestrictionIso_π (n : ℕ) (hn : n ≤ 2) :
    (continuousInhomogeneousCochains X hX).homologyπ n ≫
      (continuousInhomogeneousCochainsHomologyIso X hX n).hom ≫
      (padicRestrictionIso e he n hn).hom =
      cyclesMap r n ≫ groupCohomology.π A n :=
  toOrdinaryCohomology_π X A φ e.toLinearMap he hX n

end TauCeti.ContCohomology
