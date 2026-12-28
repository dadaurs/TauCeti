/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingCommute
public import TauCeti.RingTheory.Prismatic.Gauge.Total

/-!
# The Rees algebra action

The two maps between consecutive terms give a genuine module over
the presented algebra. The action is uniquely determined by their
values on homogeneous summands.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type*} [CommRing W] {p : ℕ} (D : Diagram W p)

/-- The representation attached to a gauge diagram. -/
def action : ReesRing W p →ₐ[W] Module.End W D.Total :=
  liftCommute p D.down D.up (D.down_up.trans D.up_down.symm) D.down_up

@[simp]
theorem action_t : D.action (Gauge.t W p) = D.down := liftCommute_t _ _ _ _ _

@[simp]
theorem action_u : D.action (Gauge.u W p) = D.up := liftCommute_u _ _ _ _ _

/-- The Rees module over the ordinary two-coordinate chart. -/
@[instance_reducible]
def reesModule : Module (ReesRing W p) D.Total :=
  Module.compHom _ D.action.toRingHom

attribute [local instance] reesModule

theorem algebraMap_smul (a : W) (x : D.Total) :
    algebraMap W (ReesRing W p) a • x = a • x := by
  change D.action (algebraMap W (ReesRing W p) a) x = _
  rw [AlgHom.commutes]
  rfl

theorem smul_action (a : ReesRing W p) (x : D.Total) :
    a • x = D.action a x := by rfl

theorem t_smul_incl (i : ℤ) (x : D.M (i + 1)) :
    Gauge.t W p • D.incl (i + 1) x = D.incl i (D.t i x) := by
  change D.action (Gauge.t W p) _ = _
  rw [action_t, down_incl]

theorem u_smul_incl (i : ℤ) (x : D.M i) :
    Gauge.u W p • D.incl i x = D.incl (i + 1) (D.u i x) := by
  change D.action (Gauge.u W p) _ = _
  rw [action_u, up_incl]

theorem action_unique (ρ : ReesRing W p →ₐ[W] Module.End W D.Total)
    (ht : ∀ i x, ρ (Gauge.t W p) (D.incl (i + 1) x) = D.incl i (D.t i x))
    (hu : ∀ i x, ρ (Gauge.u W p) (D.incl i x) = D.incl (i + 1) (D.u i x)) :
    ρ = D.action := by
  apply Gauge.hom_ext
  · apply D.total_ext
    intro i
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by simp⟩
    intro x
    rw [ht, action_t, down_incl]
  · apply D.total_ext
    intro i x
    rw [hu, action_u, up_incl]

end TauCeti.Prismatic.Gauge.Diagram
