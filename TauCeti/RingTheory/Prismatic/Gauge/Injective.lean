/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Fiber
import Mathlib.Data.Finset.Max

/-!
# Recognizing honest filtrations

The quotient of the Rees module by `t-1` embeds every term exactly
when the transition maps are injective. The proof uses both endpoints
of the support of a relation in the direct sum.
-/

public noncomputable section

open DirectSum

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type*} [CommRing W] {p : ℕ} (D : Diagram W p)

/-- Component of the shift at filtration index `j`. -/
theorem component_down (x : D.Total) (j : ℤ) :
    D.down x j = D.t j (x (j + 1)) := by
  have he : (component W ℤ D.M j).comp D.down =
      (D.t j).comp (component W ℤ D.M (j + 1)) := by
    apply D.total_ext
    intro i
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, i = k + 1 := ⟨i - 1, by simp⟩
    intro y
    rw [LinearMap.comp_apply, down_incl, LinearMap.comp_apply]
    by_cases h : k = j
    · subst k
      simp only [incl, component.lof_self]
    · rw [incl, incl, component.of, component.of, dite_eq_right h,
        dite_eq_right (show k + 1 ≠ j + 1 by omega), map_zero]
  exact DFunLike.congr_fun he x

theorem tFiber_injective (ht : ∀ j, Function.Injective (D.t j)) (i : ℤ) :
    Function.Injective (D.tFiber.ι i) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  rw [tFiber_ι, project, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hy
  obtain ⟨x, hx⟩ := hy
  have he (j : ℤ) (hj : i ≠ j) : D.t j (x (j + 1)) = x j := by
    have he' := congrArg (component W ℤ D.M j) hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, incl, component.of,
      dite_eq_right hj, sub_eq_zero] at he'
    exact (D.component_down x j).symm.trans he'
  have hv : x = 0 := by
    by_contra h
    have hs : x.support.Nonempty := by
      by_contra hn
      apply h
      ext j
      exact DFinsupp.notMem_support_iff.mp fun hj ↦ hn ⟨j, hj⟩
    let m := x.support.min' hs
    let n := x.support.max' hs
    have hm : m ∈ x.support := Finset.min'_mem _ hs
    have hn : n ∈ x.support := Finset.max'_mem _ hs
    have hi : i = n := by
      by_contra hne
      have hz : x (n + 1) = 0 := DFinsupp.notMem_support_iff.mp fun hj ↦ by
        have hlt : n + 1 ≤ n := Finset.le_max' _ _ hj
        omega
      exact DFinsupp.mem_support_iff.mp hn <| by rw [← he n hne, hz, map_zero]
    have hmn : m ≤ n := Finset.le_max' _ _ hm
    have hz : x (m - 1) = 0 := DFinsupp.notMem_support_iff.mp fun hj ↦ by
      have hlt : m ≤ m - 1 := Finset.min'_le _ _ hj
      omega
    have hm' := ht (m - 1) ((he (m - 1) (by omega)).trans (hz.trans (map_zero _).symm))
    have hnot := DFinsupp.notMem_support_iff.mpr hm'
    rw [sub_add_cancel] at hnot
    exact hnot hm
  rw [hv, map_zero] at hx
  have h := congrArg (component W ℤ D.M i) hx
  simpa only [map_zero, incl, component.lof_self] using h.symm

/-- A diagram is a filtration by submodules of the ordinary t-end precisely
when multiplication by t is injective on the terms. -/
theorem tFiber_injective_iff :
    (∀ i, Function.Injective (D.tFiber.ι i)) ↔ ∀ i, Function.Injective (D.t i) := by
  refine ⟨fun h i x y he ↦ h (i + 1) ?_, D.tFiber_injective⟩
  rw [← D.tFiber.step, ← D.tFiber.step, he]

end TauCeti.Prismatic.Gauge.Diagram
