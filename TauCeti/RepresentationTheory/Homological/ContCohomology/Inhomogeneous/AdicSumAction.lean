/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicSum
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.AdicDirectSum
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedSumAction
import TauCeti.RingTheory.Ideal.Operations

/-!
# Principal adic sums of continuous representations

The actual completion of a direct sum of complete modules satisfies the coordinate
description of a completed sum. Its diagonal action is jointly continuous whenever
the actions on the factors are.
-/

public section

namespace TopRep

open CategoryTheory Topology DirectSum

universe u v w z

variable {R : Type u} [CommRing R] {p : R}

private theorem principal_basis (V : Type*) [AddCommGroup V] [Module R V] :
    (@nhds V ((Ideal.span {p}).adicModuleTopology V) 0).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {x | ∃ y, p ^ n • y = x}) := by
  convert (Ideal.span {p}).hasBasis_nhds_zero_adicModule (M := V) using 1
  ext n x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.span_singleton_pow,
    Submodule.mem_span_singleton_smul_top_iff]

variable [t : TopologicalSpace R] {G : Type*} [Group G] {J : Type v}
  (hR : t = (Ideal.span {p}).adicTopology)
  (Y : J → TopRep.{max v w} R G) [∀ j, IsAdicComplete (Ideal.span {p}) (Y j).V]
  (hY : ∀ j, (Y j).hV3 = (Ideal.span {p}).adicModuleTopology (Y j).V)

/-- Coordinate detection, decay, lifting and uniformity for the standard projections. -/
theorem isAdicSum_adicSumπ :
    IsAdicSum p (fun j ↦ adicSumπ (Ideal.span {p}) Y hR j (hY j)) := by
  refine IsAdicSum.of_completion
    (LinearEquiv.refl R (AdicCompletion (Ideal.span {p}) (⨁ j, (Y j).V)))
    (fun j x ↦ adicSumπ_apply _ _ _ _ _ x) ?_ ?_
  · exact principal_basis (AdicCompletion (Ideal.span {p}) (⨁ j, (Y j).V))
  · intro j
    rw [hY j]
    exact principal_basis _

include hY in
/-- Joint continuity on the completed direct sum, with no uniform assumption on the
moduli of continuity of the individual actions. -/
theorem continuous_adicSum [TopologicalSpace G]
    (hact : ∀ j, Continuous fun q : G × (Y j).V ↦ (Y j).ρ q.1 q.2) :
    Continuous fun q : G × (adicSum (Ideal.span {p}) hR Y).V ↦
      (adicSum (Ideal.span {p}) hR Y).ρ q.1 q.2 :=
  (isAdicSum_adicSumπ hR Y hY).continuous_action hact

section Cohomology

variable {H : Type z} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

/-- Detection by the actual projections on the cohomology of the adically completed sum.
The bound concerns only the power torsion of the individual cohomology modules. -/
theorem injective_continuousCohomology_adicSum
    (Y : J → TopRep.{max v w z} R H) [∀ j, IsAdicComplete (Ideal.span {p}) (Y j).V]
    (hY : ∀ j, (Y j).hV3 = (Ideal.span {p}).adicModuleTopology (Y j).V)
    (hact : ∀ j, Continuous fun q : H × (Y j).V ↦ (Y j).ρ q.1 q.2)
    (hr : ∀ j, IsSMulRegular (Y j).V p) (i e : ℕ)
    (ht : ∀ j, ∀ x : continuousCohomology i (Y j), ∀ n : ℕ,
      p ^ n • x = 0 → p ^ e • x = 0) :
    Function.Injective (fun x : continuousCohomology i
      (adicSum.{u, v, max w z, z} (Ideal.span {p}) hR Y) ↦
      fun j ↦ ((continuousCohomologyFunctor R H i).map
        (adicSumπ.{u, v, max w z, z} (Ideal.span {p}) Y hR j (hY j))).hom x) := by
  have (j : J) : T2Space (Y j).V := by
    rw [hY j]
    exact Ideal.t2Space_adicModuleTopology _
  exact (isAdicSum_adicSumπ.{u, v, max w z, z} hR Y hY).injective hr
    (continuous_adicSum.{u, v, max w z, z} hR Y hY hact) hact i e ht

end Cohomology

end TopRep
