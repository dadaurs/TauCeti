/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicDegreeTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.Representative

/-!
# Degree-two comparison for arbitrary continuous actions on compact pro-p modules

The extension of the defect of an ordered section gives surjectivity of
restriction. Together with detection on the dense lattice this identifies
continuous degree two with ordinary group cohomology of the integer lattice.
-/

public noncomputable section

namespace TauCeti.ContCohomology

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Finite ι]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  [DistribMulAction (Multiplicative (ι → ℤ)) M]
  [ContinuousSMul (Multiplicative (ι → ℤ)) M]
  (hM : IsProP p (Multiplicative M))
  (ha : ∀ (g : Multiplicative (ι → ℤ)) (m : M), padicLatticeInclusion p ι g • m = g • m)

include hM in
theorem padicLatticeMap2_surjective_of_isProP : Function.Surjective (padicLatticeMap2 ha) := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | _ z =>
    obtain ⟨w, b, hw⟩ := exists_continuous_representative hM
      (fun g m ↦ by rw [← padicLatticeInclusion_apply]; exact ha g m) z
    refine ⟨w, ?_⟩
    rw [padicLatticeMap2_mk, H2pi_eq_iff, mem_B2_iff']
    refine ⟨b, continuous_of_discreteTopology, fun x y ↦ ?_⟩
    rw [Pi.sub_apply, cocyclesMap2_apply, AddMonoidHom.id_apply,
      padicLatticeInclusion_apply, padicLatticeInclusion_apply]
    exact ((congrArg (· - z.val (x, y)) (hw x y)).trans (add_sub_cancel_left _ _)).symm

/-- Restriction along the integer lattice for a compact pro-p module. -/
def padicLatticeH2EquivOfIsProP :
    H2 (Multiplicative (ι → ℤ_[p])) M ≃+ H2 (Multiplicative (ι → ℤ)) M :=
  AddEquiv.ofBijective (padicLatticeMap2 ha)
    ⟨padicLatticeMap2_injective ha, padicLatticeMap2_surjective_of_isProP hM ha⟩

variable {k : Type u} [CommRing k] {A : Rep k (Multiplicative (ι → ℤ))}
  (e : M ≃+ A) (he : ∀ (g : Multiplicative (ι → ℤ)) m, e (g • m) = A.ρ g (e m))

/-- Continuous and ordinary second cohomology agree by restriction and coefficient transport. -/
def padicLatticeH2RestrictionOfIsProP :
    H2 (Multiplicative (ι → ℤ_[p])) M ≃+ groupCohomology A 2 :=
  (padicLatticeH2EquivOfIsProP hM ha).trans
    (explicitH2AddEquivGroupCohomology (MulEquiv.refl _) e he)

theorem padicLatticeH2RestrictionOfIsProP_mk (z : Z2 (Multiplicative (ι → ℤ_[p])) M)
    (c : groupCohomology.cocycles₂ A)
    (hc : ∀ q, c q = e (z.val (padicLatticeCast p ι q.1, padicLatticeCast p ι q.2))) :
    padicLatticeH2RestrictionOfIsProP hM ha e he z = groupCohomology.H2π A c := by
  change explicitH2AddEquivGroupCohomology (MulEquiv.refl _) e he
    (padicLatticeMap2 ha z) = _
  rw [padicLatticeMap2_mk]
  refine explicitH2AddEquivGroupCohomology_mk _ _ _ _ c fun q ↦ ?_
  rw [cocyclesMap2_apply, padicLatticeInclusion_apply, padicLatticeInclusion_apply]
  exact hc q

end TauCeti.ContCohomology
