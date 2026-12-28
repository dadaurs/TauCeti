/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueSum

/-!
# Ordinary ends of direct sums of gauge diagrams

Both ordinary colimits commute with arbitrary small direct sums. The
proof constructs the universal map by descending on each summand.
-/

public noncomputable section

universe u v

open DirectSum

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type u} [CommRing W] {p : ℕ} {J : Type} {D : J → Diagram.{u, v} W p}
  {T : J → Type v} [∀ j, AddCommGroup (T j)] [∀ j, Module W (T j)]

private theorem sumUniversal [DecidableEq J] {Z : Type v} [AddCommGroup Z] [Module W Z]
    (ι : ∀ j i, (D j).M i →ₗ[W] T j) (g : ∀ i, (sum D).M i →ₗ[W] Z)
    (h : ∀ j, ∃! f : T j →ₗ[W] Z, ∀ i x, f (ι j i x) =
      g i (lof W J (fun k ↦ (D k).M i) j x)) :
    ∃! f : (⨁ j, T j) →ₗ[W] Z, ∀ i x, f (lmap (fun j ↦ ι j i) x) = g i x := by
  let f := fun j ↦ (h j).choose
  refine ⟨toModule W J Z f, ?_, ?_⟩
  · intro i x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j y =>
      rw [← lof_eq_of W, lmap_lof, toModule_lof]
      exact (h j).choose_spec.1 i y
    | add _ _ hx hy => simp only [map_add, hx, hy]
  · intro F hF
    apply DirectSum.linearMap_ext W
    intro j
    have e : F.comp (lof W J T j) = f j := by
      apply (h j).choose_spec.2
      intro i x
      rw [LinearMap.comp_apply, ← hF, lmap_lof]
    rw [e]
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, toModule_lof]

/-- The descending end of a direct sum. -/
def TEnd.sum (A : ∀ j, (D j).TEnd (T j)) : (Diagram.sum D).TEnd (⨁ j, T j) where
  ι i := lmap fun j ↦ (A j).ι i
  step i x := DirectSum.ext fun j ↦ by
    change lmap (fun k ↦ (A k).ι i) (lmap (fun k ↦ (D k).t i) x) j = _
    rw [lmap_apply, lmap_apply, TEnd.step, lmap_apply]
  universal Z _ _ g hg := by
    classical
    apply sumUniversal (fun j ↦ (A j).ι) g
    intro j
    apply (A j).universal Z (fun i ↦ (g i).comp (lof W J (fun k ↦ (D k).M i) j))
    intro i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hg i]
    exact congrArg (g i) (lmap_lof (fun k ↦ (D k).t i) j x).symm

/-- The ascending end of a direct sum. -/
def UEnd.sum (A : ∀ j, (D j).UEnd (T j)) : (Diagram.sum D).UEnd (⨁ j, T j) where
  ι i := lmap fun j ↦ (A j).ι i
  step i x := DirectSum.ext fun j ↦ by
    change lmap (fun k ↦ (A k).ι (i + 1)) (lmap (fun k ↦ (D k).u i) x) j = _
    rw [lmap_apply, lmap_apply, UEnd.step, lmap_apply]
  universal Z _ _ g hg := by
    classical
    apply sumUniversal (fun j ↦ (A j).ι) g
    intro j
    apply (A j).universal Z (fun i ↦ (g i).comp (lof W J (fun k ↦ (D k).M i) j))
    intro i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hg i]
    exact congrArg (g (i + 1)) (lmap_lof (fun k ↦ (D k).u i) j x).symm

theorem TEnd.sum_ι (A : ∀ j, (D j).TEnd (T j)) (i : ℤ) :
    (TEnd.sum A).ι i = lmap fun j ↦ (A j).ι i := by rfl

theorem UEnd.sum_ι (A : ∀ j, (D j).UEnd (T j)) (i : ℤ) :
    (UEnd.sum A).ι i = lmap fun j ↦ (A j).ι i := by rfl

end TauCeti.Prismatic.Gauge.Diagram
