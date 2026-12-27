/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicCover
public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-!
# Low-degree comparison for complete nonarchimedean p-adic modules

The action need only be continuous and additive. Restriction to the integer
lattice is automatic, and the coefficients can be identified additively
and equivariantly with any representation on that lattice.
-/

public noncomputable section

namespace TauCeti.ContCohomology

universe u v

variable {p : ℕ} [Fact p.Prime] {ι k : Type u} [Finite ι] [CommRing k]
  {M : Type v} [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M]
  [T2Space M] [NonarchimedeanAddGroup M] [CompleteSpace M]
  [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  {A : Rep k (Multiplicative (ι → ℤ))} (e : M ≃+ A)
  (he : ∀ g m, e (padicLatticeCast p ι g • m) = A.ρ g (e m))

local notation "D" => Multiplicative (ι → ℤ)
local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "f" => padicLatticeCast p ι

/-- Restriction computes degree one for complete p-adic coefficients. -/
def padicLatticeH1OfComplete : H1 Γ M ≃+ groupCohomology A 1 :=
  letI := DistribMulAction.compHom M (padicLatticeCast p ι)
  letI : ContinuousSMul D M :=
    ⟨((show Continuous (f : D → Γ) from continuous_of_discreteTopology).comp
      continuous_fst).smul continuous_snd⟩
  (padicLatticeH1EquivOfCover (hasCompactProPCover_of_complete Γ M p)
    (fun g m ↦ by rw [padicLatticeInclusion_apply]; rfl)).trans
      (explicitH1AddEquivGroupCohomology (MulEquiv.refl D) e he)

theorem padicLatticeH1OfComplete_mk (z : Z1 Γ M) (c : groupCohomology.cocycles₁ A)
    (hc : ∀ q, c q = e (z.val (f q))) :
    padicLatticeH1OfComplete e he z = groupCohomology.H1π A c := by
  let := DistribMulAction.compHom M (padicLatticeCast p ι)
  let : ContinuousSMul D M :=
    ⟨((show Continuous (f : D → Γ) from continuous_of_discreteTopology).comp
      continuous_fst).smul continuous_snd⟩
  rw [padicLatticeH1OfComplete, AddEquiv.trans_apply, padicLatticeH1EquivOfCover_apply,
    padicLatticeMap1_mk, explicitH1AddEquivGroupCohomology_apply (MulEquiv.refl D) e he]
  refine explicitH1ToGroupCohomology_mk (MulEquiv.refl D) e he _ c fun q ↦ ?_
  simp only [cocyclesMap1_apply, padicLatticeInclusion_apply]
  exact hc q

/-- Restriction computes degree two for complete p-adic coefficients. -/
def padicLatticeH2OfComplete : H2 Γ M ≃+ groupCohomology A 2 :=
  letI := DistribMulAction.compHom M (padicLatticeCast p ι)
  letI : ContinuousSMul D M :=
    ⟨((show Continuous (f : D → Γ) from continuous_of_discreteTopology).comp
      continuous_fst).smul continuous_snd⟩
  (padicLatticeH2EquivOfCover (hasCompactProPCover_of_complete Γ M p)
    (fun g m ↦ by rw [padicLatticeInclusion_apply]; rfl)).trans
      (explicitH2AddEquivGroupCohomology (MulEquiv.refl D) e he)

theorem padicLatticeH2OfComplete_mk (z : Z2 Γ M) (c : groupCohomology.cocycles₂ A)
    (hc : ∀ q, c q = e (z.val (f q.1, f q.2))) :
    padicLatticeH2OfComplete e he z = groupCohomology.H2π A c := by
  let := DistribMulAction.compHom M (padicLatticeCast p ι)
  let : ContinuousSMul D M :=
    ⟨((show Continuous (f : D → Γ) from continuous_of_discreteTopology).comp
      continuous_fst).smul continuous_snd⟩
  rw [padicLatticeH2OfComplete, AddEquiv.trans_apply, padicLatticeH2EquivOfCover_apply,
    padicLatticeMap2_mk]
  refine explicitH2AddEquivGroupCohomology_mk (MulEquiv.refl D) e he _ c fun q ↦ ?_
  simp only [cocyclesMap2_apply, padicLatticeInclusion_apply]
  exact hc q

end TauCeti.ContCohomology
