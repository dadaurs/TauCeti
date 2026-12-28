/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Total
public import TauCeti.RingTheory.Prismatic.Gauge.GlueEnd
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The two ordinary specializations of a gauge

The quotients by `t-1` and `u-1` of the graded module present the colimits
in Remark 3.4.6 of Bhatt's notes, before p-completion.
-/

public noncomputable section

open DirectSum

universe u v

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type u} [CommRing W] {p : ℕ} (D : Diagram.{u, v} W p)

/-- Specialization of an operator to the identity. -/
abbrev Fiber (s : Module.End W D.Total) :=
  D.Total ⧸ LinearMap.range (s - LinearMap.id : Module.End W D.Total)

/-- The map to the specialization. -/
abbrev project (s : Module.End W D.Total) : D.Total →ₗ[W] D.Fiber s :=
  (LinearMap.range (s - LinearMap.id : Module.End W D.Total)).mkQ

theorem project_apply (s : Module.End W D.Total) (x : D.Total) :
    D.project s (s x) = D.project s x := by
  rw [← sub_eq_zero, ← map_sub, project, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨x, rfl⟩

theorem existsUnique_project (s : Module.End W D.Total)
    {Z : Type*} [AddCommGroup Z] [Module W Z]
    (g : ∀ i, D.M i →ₗ[W] Z)
    (h : ∀ i x, DirectSum.toModule W ℤ Z g (s (D.incl i x)) = g i x) :
    ∃! f : D.Fiber s →ₗ[W] Z, ∀ i x, f (D.project s (D.incl i x)) = g i x := by
  let F := DirectSum.toModule W ℤ Z g
  have he : F.comp s = F := by
    apply D.total_ext
    intro i x
    rw [LinearMap.comp_apply, show F (D.incl i x) = g i x from toModule_lof (φ := g) W i x]
    exact h i x
  have hk : LinearMap.range (s - LinearMap.id : Module.End W D.Total) ≤ LinearMap.ker F := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun he x
  refine ⟨Submodule.liftQ _ F hk, fun i x ↦ ?_, fun f hf ↦ ?_⟩
  · exact toModule_lof (φ := g) W i x
  · have hf' : f.comp (D.project s) = F :=
      D.total_ext fun i x ↦ (hf i x).trans (toModule_lof (φ := g) W i x).symm
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact DFunLike.congr_fun hf' x

/-- The t-end exists for every gauge. -/
def tFiber : D.TEnd (D.Fiber D.down) where
  ι i := (D.project D.down).comp (D.incl i)
  step i x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← D.down_incl, project_apply]
  universal Z _ _ g hg := D.existsUnique_project D.down g fun i ↦ by
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by simp⟩
    intro x
    rw [D.down_incl, incl, toModule_lof, hg]

/-- The u-end exists for every gauge. -/
def uFiber : D.UEnd (D.Fiber D.up) where
  ι i := (D.project D.up).comp (D.incl i)
  step i x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← D.up_incl, project_apply]
  universal Z _ _ g hg := D.existsUnique_project D.up g fun i x ↦ by
    rw [D.up_incl, incl, toModule_lof, hg]

theorem tFiber_ι (i : ℤ) (x : D.M i) :
    D.tFiber.ι i x = D.project D.down (D.incl i x) := by rfl

theorem uFiber_ι (i : ℤ) (x : D.M i) :
    D.uFiber.ι i x = D.project D.up (D.incl i x) := by rfl

end TauCeti.Prismatic.Gauge.Diagram
