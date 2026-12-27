/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Map

/-!
# Continuous maps into a completed sum

We present a completed sum of separated complete modules by its coordinate projections.
The image consists of the families tending to zero adically. The topology is uniform
in the coordinates. On compact domains this description passes to continuous maps.
-/

public section

namespace TopRep

open CategoryTheory Filter Topology

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  {J : Type*} {X : TopRep.{w} k G}
  {Y : J → TopRep.{w} k G} {p : k} {π : ∀ j, X ⟶ Y j}

/-- Coordinate description of a completed sum for the powers of a scalar.
It also makes sense without completeness, when it describes the restricted product. -/
structure IsAdicSum (p : k) {X : TopRep.{w} k G} {Y : J → TopRep.{w} k G}
    (π : ∀ j, X ⟶ Y j) : Prop where
  /-- The projections distinguish elements. -/
  ext : ∀ x y : X.V, (∀ j, (π j).hom x = (π j).hom y) → x = y
  /-- Coordinates tend to zero. -/
  decay : ∀ x : X.V, ∀ n : ℕ, ∀ᶠ j in cofinite, ∃ y, p ^ n • y = (π j).hom x
  /-- Every family tending to zero is represented. -/
  lift : ∀ b : ∀ j, (Y j).V, (∀ n : ℕ, ∀ᶠ j in cofinite, ∃ a, p ^ n • a = b j) →
    ∃ x, ∀ j, (π j).hom x = b j
  /-- Uniform adic topology on the sum. -/
  uniform : (𝓝 (0 : X.V)).HasBasis (fun _ : ℕ ↦ True)
    (fun n ↦ {x | ∀ j, ∃ y, p ^ n • y = (π j).hom x})
  /-- Adic topology in each coordinate. -/
  adic : ∀ j, (𝓝 (0 : (Y j).V)).HasBasis (fun _ : ℕ ↦ True)
    (fun n ↦ {x | ∃ y, p ^ n • y = x})

namespace IsAdicSum

variable {Q : Type*} [TopologicalSpace Q] (h : IsAdicSum p π)
include h

/-- Division by a regular scalar power on its image preserves continuity. -/
lemma divide (j : J) (hr : IsSMulRegular (Y j).V p) (n : ℕ) (f : C(Q, (Y j).V))
    (hf : ∀ x, ∃ a, p ^ n • a = f x) : ∃ g : C(Q, (Y j).V), p ^ n • g = f := by
  choose g hg using hf
  refine ⟨⟨g, continuous_iff_continuousAt.mpr ?_⟩, ContinuousMap.ext hg⟩
  intro x
  have ht : Tendsto (fun y ↦ g y - g x) (𝓝 x) (𝓝 0) := by
    refine (h.adic j).tendsto_right_iff.mpr fun m _ ↦ ?_
    have hf' : Tendsto (fun y ↦ f y - f x) (𝓝 x) (𝓝 0) := by
      simpa using (f.continuous.tendsto x).sub_const (f x)
    filter_upwards [(h.adic j).tendsto_right_iff.mp hf' (n + m) trivial] with y hy
    obtain ⟨a, ha⟩ := hy
    refine ⟨a, (hr.pow n) ?_⟩
    dsimp only
    rw [smul_sub, hg, hg, ← mul_smul, ← pow_add, ha]
  simpa [ContinuousAt] using ht.add_const (g x)

/-- On a compact domain the tails of continuous maps decay uniformly. -/
lemma decay_maps [CompactSpace Q] (hr : ∀ j, IsSMulRegular (Y j).V p)
    (f : C(Q, X.V)) (n : ℕ) :
    ∀ᶠ j in cofinite, ∃ g : C(Q, (Y j).V), ∀ x, p ^ n • g x = (π j).hom (f x) := by
  let U (x : Q) := {y : Q | ∀ j, ∃ a, p ^ n • a = (π j).hom (f y - f x)}
  have hu (x : Q) : U x ∈ 𝓝 x := by
    have ht : Tendsto (fun y ↦ f y - f x) (𝓝 x) (𝓝 0) := by
      simpa using (f.continuous.tendsto x).sub_const (f x)
    exact h.uniform.tendsto_right_iff.mp ht n trivial
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hu
  have hd : ∀ᶠ j in cofinite, ∀ x ∈ t, ∃ y, p ^ n • y = (π j).hom (f x) :=
    (eventually_all_finite t.finite_toSet).mpr fun x _ ↦ h.decay (f x) n
  filter_upwards [hd] with j hj
  let c : C(Q, (Y j).V) := ⟨fun x ↦ (π j).hom (f x), (π j).hom.continuous.comp f.continuous⟩
  suffices hc : ∀ x, ∃ a, p ^ n • a = c x by
    obtain ⟨g, hg⟩ := h.divide j (hr j) n c hc
    exact ⟨g, fun x ↦ DFunLike.congr_fun hg x⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (show x ∈ ⋃ y ∈ t, U y by rw [ht]; trivial)
  obtain ⟨a, ha⟩ := hxy j
  obtain ⟨b, hb⟩ := hj y hy
  exact ⟨a + b, by rw [smul_add, ha, hb, map_sub, sub_add_cancel]; rfl⟩

/-- Uniform decay and continuity in each coordinate suffice for continuity into the sum. -/
lemma lift_maps (f : ∀ j, C(Q, (Y j).V))
    (hf : ∀ n : ℕ, ∀ᶠ j in cofinite, ∃ g : C(Q, (Y j).V), p ^ n • g = f j) :
    ∃ g : C(Q, X.V), ∀ j x, (π j).hom (g x) = f j x := by
  choose g hg using fun x ↦ h.lift (fun j ↦ f j x) fun n ↦
    (hf n).mono fun j ⟨a, ha⟩ ↦ ⟨a x, DFunLike.congr_fun ha x⟩
  refine ⟨⟨g, continuous_iff_continuousAt.mpr ?_⟩, fun j x ↦ hg x j⟩
  intro x
  have ht : Tendsto (fun y ↦ g y - g x) (𝓝 x) (𝓝 0) := by
    refine h.uniform.tendsto_right_iff.mpr fun n _ ↦ ?_
    have he (j : J) : ∀ᶠ y in 𝓝 x, ∃ a, p ^ n • a = f j y - f j x := by
      have ht' : Tendsto (fun y ↦ f j y - f j x) (𝓝 x) (𝓝 0) := by
        simpa using ((f j).continuous.tendsto x).sub_const (f j x)
      exact (h.adic j).tendsto_right_iff.mp ht' n trivial
    filter_upwards [(eventually_all_finite (eventually_cofinite.mp (hf n))).mpr
      (fun j _ ↦ he j)] with y hy
    intro j
    rw [map_sub, hg, hg]
    by_cases hj : ∃ a : C(Q, (Y j).V), p ^ n • a = f j
    · obtain ⟨a, ha⟩ := hj
      exact ⟨a y - a x, by rw [smul_sub, ← ha]; rfl⟩
    exact hy j hj
  simpa [ContinuousAt] using ht.add_const (g x)

/-- No nonzero continuous map into a Hausdorff coordinate is infinitely divisible. -/
lemma separated_maps (j : J) [T2Space (Y j).V] (f : C(Q, (Y j).V))
    (hf : ∀ n : ℕ, ∃ g : C(Q, (Y j).V), p ^ n • g = f) : f = 0 := by
  ext x
  have ht : Tendsto (fun _ : Unit ↦ f x) (pure ()) (𝓝 0) := by
    refine (h.adic j).tendsto_right_iff.mpr fun n _ ↦ ?_
    obtain ⟨g, hg⟩ := hf n
    exact Eventually.of_forall fun _ ↦ ⟨g x, DFunLike.congr_fun hg x⟩
  exact tendsto_nhds_unique tendsto_const_nhds ht

end IsAdicSum

end TopRep
