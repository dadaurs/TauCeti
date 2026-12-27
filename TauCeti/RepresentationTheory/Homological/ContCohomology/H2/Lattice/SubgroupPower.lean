/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CompactSpan
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.CrossedPower

/-!
# Crossed powers in stable subgroups

Only the initial value of a crossed homomorphism at a fixed element must
belong to the compact subgroup used to interpolate all its powers.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime] {G M : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [TotallyDisconnectedSpace M] [DistribMulAction G M] [ContinuousSMul G M]
  (hG : IsProP p G) (S : AddSubgroup M) (hs : ∀ (g : G) (m : M), m ∈ S → g • m ∈ S)
  [CompactSpace S] (hS : IsProP p (Multiplicative S))

theorem crossedPower_subgroup_intCast {E : Type*} [Group E] (π : E →* G) (b : E → M)
    (hb : ∀ x y, b (x * y) = b x + π x • b y) (x : E) (u : S) (hu : u.val = b x) (n : ℤ) :
    letI := subgroupAction S hs
    letI := subgroupAction_continuous S hs
    (crossedPower hG hS (π x) u n).val = b (x ^ n) := by
  let := subgroupAction S hs
  have := subgroupAction_continuous S hs
  have h1 : b 1 = 0 := by simpa using (hb 1 1).symm
  let L : Subgroup E :=
    { carrier := {y | b y ∈ S}
      one_mem' := by change b 1 ∈ S; rw [h1]; exact S.zero_mem
      mul_mem' := by
        intro y z hy hz
        change b (y * z) ∈ S
        rw [hb]
        exact S.add_mem hy (hs _ _ hz)
      inv_mem' := by
        intro y hy
        have e := hb y⁻¹ y
        rw [inv_mul_cancel, h1] at e
        exact (S.add_mem_cancel_right (hs (π y⁻¹) _ hy)).mp (e ▸ S.zero_mem) }
  let a : L := ⟨x, show b x ∈ S from hu ▸ u.property⟩
  let c : L → S := fun y ↦ ⟨b y.val, y.property⟩
  have hc (y z : L) : c (y * z) = c y + (π.comp L.subtype) y • c z := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add, subgroupAction_smul]
    exact hb y.val z.val
  rw [show u = c a from Subtype.ext hu]
  exact congrArg Subtype.val (crossedPower_intCast hG hS (π.comp L.subtype) c hc a n)

omit [Fact p.Prime] in
theorem hasCompactProPCover_of_isProP {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] (G : Type*) [Group G] [DistribMulAction G B]
    [CompactSpace B] [TotallyDisconnectedSpace B] (hp : IsProP p (Multiplicative B)) :
    HasCompactProPCover p G B := by
  refine fun K _ ↦ ⟨⊤, Set.subset_univ _, isCompact_univ, ?_, fun _ _ _ ↦ trivial⟩
  apply isProP_of_tendsto_pow_pow
  intro x
  exact tendsto_subtype_rng.mpr (hp.tendsto_pow_pow (Multiplicative.ofAdd x.toAdd.val))

end TauCeti.ContCohomology
