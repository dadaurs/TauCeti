/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CompactSpan
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Compact subgroups from discrete p-primary reductions

Assume the coefficients embed as a closed subgroup in a product of discrete
p-primary groups. Each projection of a compact set generates a finite group,
so the closed additive span is compact. No uniform exponent bound, finiteness
of the reductions, or surjectivity of transition maps is required.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {I M : Type*} {N : I → Type*}
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)] [∀ i, DiscreteTopology (N i)]
  (q : M →+ ∀ i, N i) (hq : IsClosedEmbedding q)
  (hp : ∀ i (x : N i), ∃ n : ℕ, p ^ n • x = 0)

include hp in
theorem finite_generated_reduction (i : I) {K : Set (N i)} (hK : IsCompact K) :
    (AddSubgroup.closure K : Set (N i)).Finite := by
  let S := AddSubgroup.closure K
  have : AddGroup.FG S := (AddGroup.fg_iff_addSubgroup_fg S).mpr
    ((AddSubgroup.fg_iff S).mpr ⟨K, rfl, hK.finite_of_discrete⟩)
  have : Finite S := AddCommGroup.finite_of_fg_isAddTorsion S (fun x ↦ by
    obtain ⟨n, hn⟩ := hp i x.val
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, Subtype.ext hn⟩)
  exact Set.toFinite (S : Set (N i))

include hq hp in
theorem isCompact_generated_of_reductions {K : Set M} (hK : IsCompact K) :
    IsCompact ((AddSubgroup.closure K).topologicalClosure : Set M) := by
  let L (i : I) := AddSubgroup.closure ((fun x ↦ q x i) '' K)
  have hf (i : I) : (L i : Set (N i)).Finite :=
    finite_generated_reduction hp i (hK.image ((continuous_apply i).comp hq.continuous))
  have hc := hq.isCompact_preimage (isCompact_pi_infinite
    (s := fun i ↦ (L i : Set (N i))) (fun i ↦ (hf i).isCompact))
  refine hc.of_isClosed_subset (AddSubgroup.isClosed_topologicalClosure _) ?_
  intro x hx i
  let f := (Pi.evalAddMonoidHom N i).comp q
  have h : AddSubgroup.closure K ≤ (L i).comap f :=
    (AddSubgroup.closure_le _).mpr fun y hy ↦ AddSubgroup.subset_closure ⟨y, hy, rfl⟩
  exact closure_minimal h ((hf i).isClosed.preimage
    ((continuous_apply i).comp hq.continuous)) hx

include hq hp in
omit [Fact p.Prime] [IsTopologicalAddGroup M] [∀ i, DiscreteTopology (N i)] in
theorem isProP_addSubgroup_of_reductions (S : AddSubgroup M) :
    IsProP p (Multiplicative S) := by
  apply isProP_of_tendsto_pow_pow
  intro x
  change Tendsto (fun n : ℕ ↦ (p ^ n : ℕ) • x.toAdd) atTop (𝓝 (0 : S))
  apply tendsto_subtype_rng.mpr
  apply hq.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨n, hn⟩ := hp i (q x.toAdd.val i)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Function.comp_apply, AddSubgroup.coe_zero, AddSubgroup.coe_nsmul, map_zero,
    map_nsmul, Pi.zero_apply, Pi.smul_apply, pow_add, mul_comm (p ^ n), mul_smul, hn, smul_zero]

include hp hq in
theorem hasCompactProPCover_of_reductions (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [DistribMulAction G M] [ContinuousSMul G M] :
    HasCompactProPCover p G M :=
  hasCompactProPCover_of_generated (fun _ ↦ isCompact_generated_of_reductions q hq hp)
    (isProP_addSubgroup_of_reductions q hq hp)

end TauCeti.ContCohomology
