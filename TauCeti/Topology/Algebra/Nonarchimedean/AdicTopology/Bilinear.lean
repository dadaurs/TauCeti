/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module

/-!
# Bilinear maps are continuous for the adic module topologies

Every bilinear operation descends modulo each ideal power in both arguments.
In particular this applies to multiplication in a possibly noncommutative
algebra equipped with the adic topology of the underlying module.
-/

public section

open Filter Topology

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Bilinear maps are jointly continuous in the adic topologies. -/
theorem LinearMap.continuous₂_adicModuleTopology (b : M →ₗ[R] N →ₗ[R] P) (I : Ideal R) :
    letI := I.adicModuleTopology M
    letI := I.adicModuleTopology N
    letI := I.adicModuleTopology P
    Continuous fun q : M × N ↦ b q.1 q.2 := by
  let := I.adicModuleTopology M
  let := I.adicModuleTopology N
  let := I.adicModuleTopology P
  apply continuous_iff_continuousAt.mpr
  intro q
  apply (I.hasBasis_nhds_adicModule (b q.1 q.2)).tendsto_right_iff.mpr
  intro n _
  have hx := continuousAt_fst (p := q) |>.eventually
    ((I.hasBasis_nhds_adicModule q.1).mem_of_mem (i := n) trivial)
  have hy := continuousAt_snd (p := q) |>.eventually
    ((I.hasBasis_nhds_adicModule q.2).mem_of_mem (i := n) trivial)
  filter_upwards [hx, hy] with z h₁ h₂
  obtain ⟨x, hx, ex⟩ := h₁
  obtain ⟨y, hy, ey⟩ := h₂
  refine ⟨b q.1 y + b x z.2, Submodule.add_mem _
    (Submodule.smul_top_le_comap_smul_top (I ^ n) (b q.1) hy)
    (Submodule.smul_top_le_comap_smul_top (I ^ n) (b.flip z.2) hx), ?_⟩
  change b q.1 q.2 + (b q.1 y + b x z.2) = b z.1 z.2
  rw [← add_assoc, ← map_add, ey, ← LinearMap.add_apply, ← map_add, ex]
