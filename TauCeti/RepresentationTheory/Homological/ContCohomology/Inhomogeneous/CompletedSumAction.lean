/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedSum

/-!
# Joint continuity for actions on completed sums

The neighbourhood of a vector modulo a fixed scalar power only involves finitely
many nonzero coordinates. Continuity of the action in these coordinates suffices
since every group element preserves divisibility on the tail.
-/

public section

namespace TopRep.IsAdicSum

open CategoryTheory Filter Topology

variable {k G J : Type*} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  {X : TopRep k G} {Y : J → TopRep k G} {p : k} {π : ∀ j, X ⟶ Y j}

/-- Joint continuity of the actions on the factors implies joint continuity on the sum. -/
theorem continuous_action (h : IsAdicSum p π)
    (hY : ∀ j, Continuous fun q : G × (Y j).V ↦ (Y j).ρ q.1 q.2) :
    Continuous fun q : G × X.V ↦ X.ρ q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  let F : G × X.V → X.V := fun q ↦ X.ρ q.1 q.2
  have ht : Tendsto (fun y ↦ F y - F x) (𝓝 x) (𝓝 0) := by
    refine h.uniform.tendsto_right_iff.mpr fun n _ ↦ ?_
    have he (j : J) : ∀ᶠ y in 𝓝 x, ∃ a, p ^ n • a = (π j).hom (F y - F x) := by
      have hc : Continuous fun y ↦ (π j).hom (F y) := by
        simp only [F, hom_comm_apply]
        exact (hY j).comp (continuous_fst.prodMk ((π j).hom.continuous.comp continuous_snd))
      have hz : Tendsto (fun y ↦ (π j).hom (F y - F x)) (𝓝 x) (𝓝 0) := by
        simpa [map_sub] using (hc.tendsto x).sub_const ((π j).hom (F x))
      exact (h.adic j).tendsto_right_iff.mp hz n trivial
    have hx : Tendsto (fun y : G × X.V ↦ y.2 - x.2) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_snd.tendsto x).sub_const x.2
    filter_upwards [h.uniform.tendsto_right_iff.mp hx n trivial,
      (eventually_all_finite (eventually_cofinite.mp (h.decay x.2 n))).mpr
        (fun j _ ↦ he j)] with y hy hy'
    intro j
    by_cases hj : ∃ a, p ^ n • a = (π j).hom x.2
    · obtain ⟨a, ha⟩ := hj
      obtain ⟨b, hb⟩ := hy j
      refine ⟨(Y j).ρ y.1 (b + a) - (Y j).ρ x.1 a, ?_⟩
      rw [smul_sub, ← map_smul, ← map_smul, smul_add, hb, ha, map_sub, sub_add_cancel]
      simp only [F, map_sub, hom_comm_apply]
    exact hy' j hj
  simpa [ContinuousAt, F] using ht.add_const (F x)

end TopRep.IsAdicSum
