/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.TwistedExtension
public import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Dense abelian lifts of a two-cocycle

An abstract primitive over a dense abelian group gives a closed abelian subgroup
of the extension. For compact coefficients its projection to the base is onto.
This does not require the primitive to extend continuously.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {G E H : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [CompactSpace E]
  [CommGroup H]

theorem exists_closed_commutative_lift (π : E →ₜ* G) (u : H →* E)
    (hd : DenseRange (π ∘ u)) :
    ∃ S : Subgroup E, IsClosed (S : Set E) ∧ IsMulCommutative S ∧
      ∀ g : G, ∃ x : S, π x = g := by
  have : IsMulCommutative u.range := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := u.rangeRestrict_surjective a
    obtain ⟨y, rfl⟩ := u.rangeRestrict_surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  let S := u.range.topologicalClosure
  have hS : IsClosed (S : Set E) := u.range.isClosed_topologicalClosure
  refine ⟨S, hS, inferInstance, fun g ↦ ?_⟩
  have hg : g ∈ π '' (S : Set E) := by
    refine hd.induction_on g (hS.isCompact.image π.continuous).isClosed ?_
    exact fun h ↦ ⟨u h, u.range.le_topologicalClosure ⟨h, rfl⟩, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hg
  exact ⟨⟨x, hx⟩, rfl⟩

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [T2Space M] [CompactSpace M] [IsTopologicalGroup G] [CompactSpace G]
  [DistribMulAction G M] [ContinuousSMul G M]

theorem exists_closed_commutative_lift_of_primitive (z : Z2 G M)
    (f : H →* G) (hf : DenseRange f) (c : H → M)
    (hc : ∀ g h, f g • c h - c (g * h) + c g = z.val (f g, f h)) :
    letI := twistedExtensionGroup z
    ∃ S : Subgroup (M × G), IsClosed (S : Set (M × G)) ∧ IsMulCommutative S ∧
      ∀ g : G, ∃ x : S, twistedProjection z x = g := by
  let := twistedExtensionGroup z
  have := twistedExtension_topological z
  apply exists_closed_commutative_lift (twistedProjection z) (twistedLift z f c hc)
  simpa only [Function.comp_def, twistedProjection_lift] using hf

end TauCeti.ContCohomology
