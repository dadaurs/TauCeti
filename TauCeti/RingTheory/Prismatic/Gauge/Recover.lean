/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Action

/-!
# Recovering a diagram from a graded representation

On any fixed family of summands, the two adjacency conditions precisely
recover the two operators. Both round trips are identities.
-/

public noncomputable section

open DirectSum

namespace TauCeti.Prismatic.Gauge

universe v

variable {W : Type*} [CommRing W] {p : ℕ}
  {M : ℤ → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module W (M i)]

local notation "L" => DirectSum.lof W ℤ M
local notation "C" => DirectSum.component W ℤ M

/-- The generator test for the grading, in filtration indices. -/
structure IsGraded (ρ : ReesRing W p →ₐ[W] Module.End W (⨁ i, M i)) : Prop where
  down (i : ℤ) (x : M (i + 1)) : ρ (t W p) (L (i + 1) x) ∈ LinearMap.range (L i)
  up (i : ℤ) (x : M i) : ρ (u W p) (L i x) ∈ LinearMap.range (L (i + 1))

variable {ρ : ReesRing W p →ₐ[W] Module.End W (⨁ i, M i)} (h : IsGraded ρ)

namespace IsGraded

include h

theorem down_component (i : ℤ) (x : M (i + 1)) :
    L i (C i (ρ (t W p) (L (i + 1) x))) = ρ (t W p) (L (i + 1) x) := by
  obtain ⟨y, hy⟩ := h.down i x
  rw [← hy, DirectSum.component.lof_self]

theorem up_component (i : ℤ) (x : M i) :
    L (i + 1) (C (i + 1) (ρ (u W p) (L i x))) = ρ (u W p) (L i x) := by
  obtain ⟨y, hy⟩ := h.up i x
  rw [← hy, DirectSum.component.lof_self]

/-- Restrict the two operators to their homogeneous sources and targets. -/
@[expose]
def diagram : Diagram W p where
  M := M
  t i := C i ∘ₗ ρ (t W p) ∘ₗ L (i + 1)
  u i := C (i + 1) ∘ₗ ρ (u W p) ∘ₗ L i
  tu i x := by
    simp only [LinearMap.comp_apply, h.up_component, ← mul_apply_eq_comp, ← map_mul,
      t_mul_u, map_natCast, natCast_apply_eq_smul, map_nsmul, DirectSum.component.lof_self]
  ut i x := by
    simp only [LinearMap.comp_apply, h.down_component, ← mul_apply_eq_comp, ← map_mul,
      u_mul_t, map_natCast, natCast_apply_eq_smul, map_nsmul, DirectSum.component.lof_self]

theorem action_diagram : h.diagram.action = ρ :=
  (h.diagram.action_unique ρ (fun i x ↦ (h.down_component i x).symm)
    (fun i x ↦ (h.up_component i x).symm)).symm

end IsGraded

namespace Diagram

variable (D : Diagram W p)

theorem isGraded_action : IsGraded D.action where
  down i x := ⟨D.t i x, by rw [D.action_t]; exact (D.down_incl i x).symm⟩
  up i x := ⟨D.u i x, by rw [D.action_u]; exact (D.up_incl i x).symm⟩

theorem diagram_action : D.isGraded_action.diagram = D := by
  have ht : (fun i ↦ DirectSum.component W ℤ D.M i ∘ₗ D.action (Gauge.t W p) ∘ₗ
      D.incl (i + 1)) = D.t := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, action_t, down_incl, incl, DirectSum.component.lof_self]
  have hu : (fun i ↦ DirectSum.component W ℤ D.M (i + 1) ∘ₗ D.action (Gauge.u W p) ∘ₗ
      D.incl i) = D.u := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, action_u, up_incl, incl, DirectSum.component.lof_self]
  unfold IsGraded.diagram
  cases D
  congr

end Diagram

end TauCeti.Prismatic.Gauge
