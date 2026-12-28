/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Forget
public import TauCeti.RingTheory.Prismatic.Gauge.GradedHom

/-!
# Full faithfulness for filtered modules

Rees-linear maps preserving the grading correspond to the filtered linear
maps on the underlying modules. Exhaustiveness replaces any boundedness
or finite generation hypothesis.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.Filtration

open Diagram

variable {W : Type*} [CommRing W] {p : ℕ}
  {T U : Type*} [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U]
  (F : Filtration W p T) (G : Filtration W p U)

/-- Linear maps preserving every filtration step. -/
abbrev Maps := {f : T →ₗ[W] U // ∀ i, ∀ x ∈ F.step i, f x ∈ G.step i}

/-- The map on homogeneous pieces induced by a filtered linear map. -/
def onSteps (f : F.Maps G) : Hom F.diagram G.diagram where
  map i := (f.val.comp (F.step i).subtype).codRestrict (G.step i) fun x ↦
    f.property i x x.property
  down _ _ := Subtype.ext rfl
  up _ x := Subtype.ext (map_nsmul f.val p (x : T))

private theorem descend (g : Hom F.diagram G.diagram) :
    ∃! f : T →ₗ[W] U, ∀ i (x : F.step i), f x = (g.map i x : U) := by
  let b : ∀ i, F.diagram.M i →ₗ[W] U := fun i ↦ (G.step i).subtype.comp (g.map i)
  obtain ⟨k, hk, _⟩ := F.diagram.existsUnique_project F.diagram.down b fun i ↦ by
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by simp⟩
    intro x
    rw [down_incl, Diagram.incl, DirectSum.toModule_lof]
    exact congrArg Subtype.val (g.down j x)
  refine ⟨k.comp F.forgetEquiv.symm.toLinearMap, ?_, ?_⟩
  · intro i x
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← F.forgetEquiv_ι i x,
      LinearEquiv.symm_apply_apply, tFiber_ι]
    exact hk i x
  · intro f hf
    apply LinearMap.ext
    intro x
    obtain ⟨i, hi⟩ := F.exhaustive x
    let y : F.step i := ⟨x, hi⟩
    change f y = k (F.forgetEquiv.symm y)
    rw [hf i y, ← F.forgetEquiv_ι i y, LinearEquiv.symm_apply_apply, tFiber_ι]
    exact (hk i y).symm

/-- Each morphism of Rees diagrams descends to a filtered linear map. -/
def underlying (g : Hom F.diagram G.diagram) : F.Maps G := by
  refine ⟨(F.descend G g).choose, fun i x hx ↦ ?_⟩
  exact ((F.descend G g).choose_spec.1 i ⟨x, hx⟩).symm ▸ (g.map i ⟨x, hx⟩).property

theorem underlying_apply (g : Hom F.diagram G.diagram) (i : ℤ) (x : F.step i) :
    (F.underlying G g).val x = (g.map i x : U) :=
  (F.descend G g).choose_spec.1 i x

/-- Filtered maps are exactly morphisms of Rees diagrams. -/
def diagramEquiv : F.Maps G ≃ Hom F.diagram G.diagram where
  toFun := F.onSteps G
  invFun := F.underlying G
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨i, hi⟩ := F.exhaustive x
    exact F.underlying_apply G (F.onSteps G f) i ⟨x, hi⟩
  right_inv g := by
    apply Hom.ext
    funext i
    exact LinearMap.ext fun x ↦ Subtype.ext (F.underlying_apply G g i x)

/-- Full faithfulness for the Rees representation over the two-coordinate ring. -/
def reesHomEquiv : F.Maps G ≃ GradedHom F.diagram G.diagram :=
  (F.diagramEquiv G).trans (homEquiv _ _)

end TauCeti.Prismatic.Gauge.Filtration
