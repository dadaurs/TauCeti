/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Basic
public import Mathlib.Algebra.DirectSum.Module

/-!
# Homogeneous shifts on the direct sum of a gauge

The operators on the direct sum have degrees +1 and -1 in the grading
of Bhatt, Construction 3.3.1. The summands are indexed by filtration index.
-/

public noncomputable section

open DirectSum

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type*} [CommRing W] {p : ℕ} (D : Diagram W p)

/-- Underlying module of finite sums of homogeneous vectors. -/
abbrev Total := ⨁ i, D.M i

/-- Inclusion of the summand of degree `-i`. -/
abbrev incl (i : ℤ) := DirectSum.lof W ℤ D.M i

theorem total_ext {N : Type*} [AddCommGroup N] [Module W N] {f g : D.Total →ₗ[W] N}
    (h : ∀ i x, f (D.incl i x) = g (D.incl i x)) : f = g :=
  by
    apply DirectSum.linearMap_ext
    exact fun i ↦ LinearMap.ext (h i)

/-- Multiplication by the Rees parameter. -/
def down : Module.End W D.Total :=
  DirectSum.toModule W ℤ _ (Equiv.piCongrLeft (fun i ↦ D.M i →ₗ[W] D.Total)
    (Equiv.addRight (1 : ℤ)) fun i ↦ (D.incl i).comp (D.t i))

/-- Multiplication by the complementary parameter. -/
def up : Module.End W D.Total :=
  DirectSum.toModule W ℤ _ fun i ↦ (D.incl (i + 1)).comp (D.u i)

@[simp]
theorem down_incl (i : ℤ) (x : D.M (i + 1)) :
    D.down (D.incl (i + 1) x) = D.incl i (D.t i x) := by
  rw [down, incl, toModule_lof]
  exact DFunLike.congr_fun (Equiv.piCongrLeft_apply_apply
    (fun i ↦ D.M i →ₗ[W] D.Total) (Equiv.addRight (1 : ℤ))
    (fun j ↦ (D.incl j).comp (D.t j)) i) x

@[simp]
theorem up_incl (i : ℤ) (x : D.M i) :
    D.up (D.incl i x) = D.incl (i + 1) (D.u i x) := by
  rw [up, incl, toModule_lof]
  rfl

theorem down_up : D.down * D.up = p := by
  apply D.total_ext
  intro i x
  rw [mul_apply_eq_comp, up_incl, down_incl, D.tu, map_nsmul, natCast_apply_eq_smul]

theorem up_down : D.up * D.down = p := by
  apply D.total_ext
  intro i
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by simp⟩
  intro x
  rw [mul_apply_eq_comp, down_incl, up_incl, D.ut, map_nsmul, natCast_apply_eq_smul]

end TauCeti.Prismatic.Gauge.Diagram
