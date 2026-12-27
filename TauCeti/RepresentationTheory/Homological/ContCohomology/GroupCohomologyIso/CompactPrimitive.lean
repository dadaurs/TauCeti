/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CompactSpan
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicPrimitive

/-!
# Extending lattice primitives beyond compact coefficients

A primitive on the lattice takes values in any stable subgroup containing
its values on the generators and the image of its coboundary. Thus the
compact pro-p case applies even to noncompact coefficient modules.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative

variable {G M : Type*} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [TopologicalSpace M] [DistribMulAction G M]

/-- Corestrict a cocycle to a stable subgroup containing its values. -/
@[expose] def subgroupCocycle [IsTopologicalAddGroup M]
    (S : AddSubgroup M) (hs : ∀ (g : G) (m : M), m ∈ S → g • m ∈ S)
    (z : Z2 G M) (hz : ∀ x, z.val x ∈ S) :
    letI := subgroupAction S hs
    Z2 G S := by
  let := subgroupAction S hs
  refine ⟨fun x ↦ ⟨z.val x, hz x⟩, mem_Z2_iff.mpr
    ⟨(mem_Z2_iff.mp z.property).1.subtype_mk _, fun g h j ↦ ?_⟩⟩
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, subgroupAction_smul]
  exact (mem_Z2_iff.mp z.property).2 g h j

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]

local notation "f" => padicLatticeCast p ι

omit [TopologicalSpace M] in
theorem lattice_primitive_mem [DecidableEq ι] (S : AddSubgroup M)
    (hs : ∀ (g : Multiplicative (ι → ℤ_[p])) (m : M), m ∈ S → g • m ∈ S)
    (c : Multiplicative (ι → ℤ) → M)
    (hc : ∀ x y, f x • c y - c (x * y) + c x ∈ S)
    (he : ∀ i, c (ofAdd (Pi.single i 1)) ∈ S) (x : Multiplicative (ι → ℤ)) : c x ∈ S := by
  let := Fintype.ofFinite ι
  have h1 : c 1 ∈ S := by simpa using hc 1 1
  let L : Subgroup (Multiplicative (ι → ℤ)) :=
    { carrier := {y | c y ∈ S}
      one_mem' := h1
      mul_mem' := by
        intro a b ha hb
        have e := S.sub_mem (S.add_mem (hs (f a) _ hb) ha) (hc a b)
        change c (a * b) ∈ S
        convert e using 1
        abel
      inv_mem' := by
        intro a ha
        have e := hc a⁻¹ a
        rw [inv_mul_cancel] at e
        exact (S.add_mem_cancel_left (S.sub_mem (hs _ _ ha) h1)).mp e }
  have h : ∏ i, (ofAdd (Pi.single i 1) : Multiplicative (ι → ℤ)) ^ x.toAdd i = x := by
    apply toAdd.injective
    funext j
    simp [toAdd_prod, Finset.sum_apply, Pi.single_apply]
  change x ∈ L
  rw [← h]
  exact L.prod_mem fun i _ ↦ L.zpow_mem (he i) _

variable [IsTopologicalAddGroup M] [TotallyDisconnectedSpace M] [T2Space M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  (hC : HasCompactProPCover p (Multiplicative (ι → ℤ_[p])) M)

include hC in
theorem existsUnique_continuous_primitive_of_cover (z : Z2 (Multiplicative (ι → ℤ_[p])) M)
    (c : Multiplicative (ι → ℤ) → M)
    (hc : ∀ g h, f g • c h - c (g * h) + c g = z.val (f g, f h)) :
    ∃! b : Multiplicative (ι → ℤ_[p]) → M, Continuous b ∧
      (∀ g h, g • b h - b (g * h) + b g = z.val (g, h)) ∧ ∀ g, b (f g) = c g := by
  classical
  obtain ⟨S, hS, hK, hp, hs⟩ := hC _ ((isCompact_range (mem_Z2_iff.mp z.property).1).union
    (Set.finite_range (fun i : ι ↦ c (ofAdd (Pi.single i 1)))).isCompact)
  have hz (x) : z.val x ∈ S := hS (.inl ⟨x, rfl⟩)
  have hcs := lattice_primitive_mem S hs c (fun x y ↦ (hc x y).symm ▸ hz (f x, f y))
    (fun i ↦ hS (.inr ⟨i, rfl⟩))
  have : CompactSpace S := isCompact_iff_compactSpace.mp hK
  let := subgroupAction S hs
  have := subgroupAction_continuous S hs
  obtain ⟨b, ⟨hb, he, hr⟩, -⟩ := existsUnique_continuous_primitive hp
    (subgroupCocycle S hs z hz) (fun x ↦ ⟨c x, hcs x⟩) (fun x y ↦ by
      apply Subtype.ext
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, subgroupAction_smul]
      exact hc x y)
  have hb' := continuous_subtypeVal.comp hb
  refine ⟨fun x ↦ (b x).val, ⟨hb', ?_, fun g ↦ congrArg Subtype.val (hr g)⟩, ?_⟩
  · intro g h
    have e := congrArg Subtype.val (he g h)
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, subgroupAction_smul] at e
    exact e
  · rintro a ⟨ha, -, h⟩
    apply (denseRange_padicLatticeCast p ι).equalizer ha hb'
    exact funext fun g ↦ (h g).trans (congrArg Subtype.val (hr g)).symm

include hC in
theorem existsUnique_continuous_crossed_of_cover (c : Multiplicative (ι → ℤ) → M)
    (hc : ∀ g h, c (g * h) = f g • c h + c g) :
    ∃! z : Z1 (Multiplicative (ι → ℤ_[p])) M, ∀ g, z.val (f g) = c g := by
  obtain ⟨b, ⟨hb, he, hr⟩, -⟩ := existsUnique_continuous_primitive_of_cover hC
    (0 : Z2 (Multiplicative (ι → ℤ_[p])) M) c (fun g h ↦ by
      change f g • c h - c (g * h) + c g = 0
      rw [hc]
      abel)
  refine ⟨⟨b, mem_Z1_iff.mpr ⟨hb, ?_⟩⟩, hr, ?_⟩
  · intro g h
    have e : g • b h - b (g * h) + b g = 0 := he g h
    exact (sub_eq_zero.mp (by
      rw [← e]
      abel : g • b h + b g - b (g * h) = 0)).symm
  · intro z hz
    exact Subtype.ext ((denseRange_padicLatticeCast p ι).equalizer
      (mem_Z1_iff.mp z.property).1 hb (funext fun g ↦ (hz g).trans (hr g).symm))

end TauCeti.ContCohomology
