/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.SubgroupPower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.Exchange

/-!
# Continuous exchange of two integer powers

Exchanging powers of two lifts produces a fibre difference which extends
continuously in both p-adic exponents. The lifts need not commute.
-/

public noncomputable section

namespace TauCeti.ContCohomology.FibreCoordinates

variable {p : ℕ} [Fact p.Prime] {G M D E : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [TotallyDisconnectedSpace M] [DistribMulAction G M] [ContinuousSMul G M]
  [CommGroup D] [DistribMulAction D M] [Group E] {π : E →* D} (T : FibreCoordinates π M)
  (hG : IsProP p G) (hM : HasCompactProPCover p G M) (f : D →* G)
  (ha : ∀ (g : D) (m : M), f g • m = g • m)

include T hG hM ha in
theorem exists_continuous_exchange (a b : E) :
    ∃ F : ℤ_[p] × ℤ_[p] → M, Continuous F ∧
      ∀ n m : ℤ, F (n, m) = T.exchange (a ^ n) (b ^ m) := by
  obtain ⟨S, h, hK, hp, hs⟩ := hM {T.exchange a b} isCompact_singleton
  have : CompactSpace S := isCompact_iff_compactSpace.mp hK
  let := subgroupAction S hs
  have := subgroupAction_continuous S hs
  let ρ := f.comp π
  let u : S := ⟨T.exchange a b, h (Set.mem_singleton _)⟩
  let v := fun t : ℤ_[p] ↦ crossedPower hG hp (ρ b) u t
  have hv : Continuous v := (continuous_crossedPower hG hp (ρ b)).comp
    (show Continuous fun t : ℤ_[p] ↦ (t, u) from continuous_id.prodMk continuous_const)
  refine ⟨fun q ↦ (crossedPower hG hp (ρ a) (v q.2) q.1).val,
    continuous_subtypeVal.comp ((continuous_crossedPower hG hp (ρ a)).comp
      (continuous_fst.prodMk (hv.comp continuous_snd))), fun n m ↦ ?_⟩
  have he : (v m).val = T.exchange a (b ^ m) :=
    crossedPower_subgroup_intCast hG S hs hp ρ (T.exchange a) (fun x y ↦ by
      rw [exchange_mul_right, show ρ x = f (π x) from rfl, ha]) b u rfl m
  exact crossedPower_subgroup_intCast hG S hs hp ρ (fun x ↦ T.exchange x (b ^ m))
    (fun x y ↦ by rw [exchange_mul_left, show ρ x = f (π x) from rfl, ha]) a (v m) he n

end TauCeti.ContCohomology.FibreCoordinates
