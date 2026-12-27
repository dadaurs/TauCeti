/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CompactPrimitive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicDegreeTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.Representative

/-!
# Low-degree restriction for coefficients covered by compact pro-p subgroups

For a continuous action of a finite product of p-adic integer groups, restriction
to the dense integer lattice induces isomorphisms in degrees one and two when
every compact set of coefficients lies in a compact stable pro-p subgroup.
-/

public noncomputable section

namespace TauCeti.ContCohomology

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Finite ι]

local notation "D" => Multiplicative (ι → ℤ)
local notation "Γ" => Multiplicative (ι → ℤ_[p])

variable {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [TotallyDisconnectedSpace M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  [DistribMulAction (Multiplicative (ι → ℤ)) M]
  [ContinuousSMul (Multiplicative (ι → ℤ)) M]
  (hC : HasCompactProPCover p (Multiplicative (ι → ℤ_[p])) M)
  (ha : ∀ (g : Multiplicative (ι → ℤ)) (m : M), padicLatticeInclusion p ι g • m = g • m)

/-- Restriction along the dense integer lattice in degree one. -/
def padicLatticeMap1 : H1 Γ M →+ H1 D M :=
  explicitMap1 _ M _ M (padicLatticeInclusion p ι) (AddMonoidHom.id M) continuous_id ha

omit [TotallyDisconnectedSpace M] [T2Space M] in
theorem padicLatticeMap1_mk (z : Z1 Γ M) :
    padicLatticeMap1 ha z = (cocyclesMap1 _ M _ M (padicLatticeInclusion p ι)
      (AddMonoidHom.id M) continuous_id ha z : H1 D M) :=
  explicitMap1_mk _ _ _ _ _ _ _ _ _

omit [TotallyDisconnectedSpace M] in
theorem padicLatticeMap1_injective : Function.Injective (padicLatticeMap1 ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [padicLatticeMap1_mk, H1pi_eq_zero_iff, mem_B1_iff, H1pi_eq_zero_iff, mem_B1_iff]
    rintro ⟨m, hm⟩
    have e : (fun g : Γ ↦ g • m - m) = z.val := by
      refine (denseRange_padicLatticeCast p ι).equalizer
        ((continuous_id.smul continuous_const).sub continuous_const)
        (mem_Z1_iff.mp z.property).1 ?_
      funext g
      have h := hm g
      rw [cocyclesMap1_apply, ← ha, padicLatticeInclusion_apply] at h
      exact h
    exact ⟨m, congrFun e⟩

include hC in
theorem padicLatticeMap1_surjective_of_cover : Function.Surjective (padicLatticeMap1 ha) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨z, hz, -⟩ := existsUnique_continuous_crossed_of_cover hC c.val (fun g h ↦ by
      rw [← padicLatticeInclusion_apply, ha]
      exact (mem_Z1_iff.mp c.property).2 g h)
    refine ⟨z, ?_⟩
    rw [padicLatticeMap1_mk]
    apply congrArg (fun a : Z1 D M ↦ (a : H1 D M))
    refine Subtype.ext (funext fun g ↦ ?_)
    rw [cocyclesMap1_apply, padicLatticeInclusion_apply]
    exact hz g

include hC in
theorem padicLatticeMap2_injective_of_cover : Function.Injective (padicLatticeMap2 ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [padicLatticeMap2_mk, H2pi_eq_zero_iff, mem_B2_iff', H2pi_eq_zero_iff, mem_B2_iff']
    rintro ⟨c, -, hc⟩
    obtain ⟨b, ⟨hb, he, -⟩, -⟩ := existsUnique_continuous_primitive_of_cover hC z c
      (fun g h ↦ by
        have e := hc g h
        simp only [cocyclesMap2_apply, ← ha, padicLatticeInclusion_apply] at e
        exact e)
    exact ⟨b, hb, he⟩

include hC in
theorem padicLatticeMap2_surjective_of_cover : Function.Surjective (padicLatticeMap2 ha) := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | _ z =>
    obtain ⟨w, b, hw⟩ := exists_continuous_representative_of_cover hC
      (fun g m ↦ by rw [← padicLatticeInclusion_apply]; exact ha g m) z
    refine ⟨w, ?_⟩
    rw [padicLatticeMap2_mk, H2pi_eq_iff, mem_B2_iff']
    refine ⟨b, continuous_of_discreteTopology, fun x y ↦ ?_⟩
    rw [Pi.sub_apply, cocyclesMap2_apply, AddMonoidHom.id_apply,
      padicLatticeInclusion_apply, padicLatticeInclusion_apply]
    exact ((congrArg (· - z.val (x, y)) (hw x y)).trans (add_sub_cancel_left _ _)).symm

/-- Restriction computes degree one with coefficients covered by compact pro-p subgroups. -/
def padicLatticeH1EquivOfCover : H1 Γ M ≃+ H1 D M :=
  AddEquiv.ofBijective (padicLatticeMap1 ha)
    ⟨padicLatticeMap1_injective ha, padicLatticeMap1_surjective_of_cover hC ha⟩

/-- Restriction computes degree two with coefficients covered by compact pro-p subgroups. -/
def padicLatticeH2EquivOfCover : H2 Γ M ≃+ H2 D M :=
  AddEquiv.ofBijective (padicLatticeMap2 ha)
    ⟨padicLatticeMap2_injective_of_cover hC ha, padicLatticeMap2_surjective_of_cover hC ha⟩

theorem padicLatticeH1EquivOfCover_apply (x : H1 Γ M) :
    padicLatticeH1EquivOfCover hC ha x = padicLatticeMap1 ha x := (rfl)

theorem padicLatticeH2EquivOfCover_apply (x : H2 Γ M) :
    padicLatticeH2EquivOfCover hC ha x = padicLatticeMap2 ha x := (rfl)

end TauCeti.ContCohomology
