/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Filtration

/-!
# Forgetting a filtration via the t-chart

Evaluation at t = 1 identifies the ordinary Rees specialization with the
original filtered module. This is the submodule case of the first property
in Bhatt, Proposition 2.2.6.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.Filtration

variable {W : Type*} [CommRing W] {p : ℕ} {T : Type*} [AddCommGroup T] [Module W T]
  (F : Filtration W p T)

/-- The evaluation of homogeneous vectors by their given inclusions. -/
def forgetMap : F.diagram.Fiber F.diagram.down →ₗ[W] T :=
  (F.diagram.tFiber.universal T (fun i ↦ (F.step i).subtype) (fun _ _ ↦ rfl)).choose

theorem forgetMap_ι (i : ℤ) (x : F.step i) :
    F.forgetMap (F.diagram.tFiber.ι i x) = x :=
  (F.diagram.tFiber.universal T (fun j ↦ (F.step j).subtype)
    (fun _ _ ↦ rfl)).choose_spec.1 i x

theorem bijective_forgetMap : Function.Bijective F.forgetMap := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i, y, rfl⟩ := F.diagram.exhaustive_tFiber x
    have he : y = 0 := Subtype.ext ((F.forgetMap_ι i y).symm.trans hx)
    rw [he, map_zero]
  · intro x
    obtain ⟨i, hi⟩ := F.exhaustive x
    exact ⟨_, F.forgetMap_ι i ⟨x, hi⟩⟩

/-- Forgetting via ordinary specialization of the Rees diagram. -/
def forgetEquiv : F.diagram.Fiber F.diagram.down ≃ₗ[W] T :=
  LinearEquiv.ofBijective _ F.bijective_forgetMap

theorem forgetEquiv_ι (i : ℤ) (x : F.step i) :
    F.forgetEquiv (F.diagram.tFiber.ι i x) = x :=
  F.forgetMap_ι i x

/-- The comparison carries the reconstructed filtration to the given one,
term by term. -/
theorem map_imageFiltration (i : ℤ) :
    (F.diagram.imageFiltration.step i).map F.forgetEquiv.toLinearMap = F.step i := by
  rw [Diagram.imageFiltration_step]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := hz
    rw [LinearEquiv.coe_toLinearMap, F.forgetEquiv_ι]
    exact y.property
  · intro hx
    exact ⟨_, show _ ∈ LinearMap.range (F.diagram.tFiber.ι i) from ⟨⟨x, hx⟩, rfl⟩,
      F.forgetEquiv_ι i ⟨x, hx⟩⟩

end TauCeti.Prismatic.Gauge.Filtration
