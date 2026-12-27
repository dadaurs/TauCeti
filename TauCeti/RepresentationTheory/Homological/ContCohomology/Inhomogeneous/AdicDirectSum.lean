/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedSumCohomology
public import TauCeti.RingTheory.AdicCompletion.DirectSum
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.Ideal.Operations

/-!
# Completed coefficient sums via adic completion

For a topological representation on the adic completion of a direct sum, the canonical
projections satisfy the coordinate hypotheses of the completed-sum cohomology theorem.
-/

public section

namespace TopRep.IsAdicSum

open CategoryTheory DirectSum Topology

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  {J : Type*} {X : TopRep.{w} k G} {Y : J → TopRep.{w} k G}
  {p : k} {π : ∀ j, X ⟶ Y j} [∀ j, IsAdicComplete (Ideal.span {p}) (Y j).V]

/-- Identify an adically topologized representation on the completed direct sum by its
canonical projection formula. No decay, lifting, or uniformity hypotheses are needed. -/
theorem of_completion
    (e : X.V ≃ₗ[k] AdicCompletion (Ideal.span {p}) (⨁ j, (Y j).V))
    (he : ∀ j x, (π j).hom x = adicCoord (Ideal.span {p}) (fun j ↦ (Y j).V) j (e x))
    (hX : (𝓝 (0 : X.V)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ {x | ∃ y, p ^ n • y = x}))
    (hY : ∀ j, (𝓝 (0 : (Y j).V)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {x | ∃ y, p ^ n • y = x})) : IsAdicSum p π where
  ext x y h := e.injective (adicCoord_ext _ _ fun j ↦ by rw [← he, ← he, h])
  decay x n := by
    simpa only [he, Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff] using
      adicCoord_decay (Ideal.span {p}) (fun j ↦ (Y j).V) (e x) n
  lift b hb := by
    obtain ⟨x, hx⟩ := exists_adicCoord_eq (Ideal.span {p}) (fun j ↦ (Y j).V) b
      (by simpa only [Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff])
    exact ⟨e.symm x, fun j ↦ by rw [he, e.apply_symm_apply, hx]⟩
  uniform := by
    have hpow (x : X.V) (n : ℕ) :
        (∀ j, ∃ y, p ^ n • y = (π j).hom x) ↔ ∃ y, p ^ n • y = x := by
      have h := eval_eq_zero_iff_adicCoord_mem (Ideal.span {p}) (fun j ↦ (Y j).V)
        (n := n) (x := e x)
      rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
        (Submodule.fg_span_singleton p)] at h
      simp only [Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff, ← he] at h
      rw [← h]
      exact e.surjective.exists.trans (exists_congr fun y ↦ by rw [← map_smul, e.injective.eq_iff])
    simpa only [hpow] using hX
  adic := hY

end TopRep.IsAdicSum
