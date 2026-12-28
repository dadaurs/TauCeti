/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Glue
public import Mathlib.Algebra.DirectSum.Module

/-!
# Breuil–Kisin reindexing on diagrams

In the conventions of Bhatt, *Prismatic F-gauges*, Remark 4.3.5, the
i-th Breuil–Kisin twist has j-th piece equal to the original (i+j)-th
piece. The maps to both ends must respect this reindexing.
-/

public noncomputable section

universe u v

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type u} [CommRing W] {p : ℕ} (D : Diagram.{u, v} W p)

/-- The transport between the indices used in a shifted adjacent map. -/
def shiftSucc (i j : ℤ) : D.M (i + (j + 1)) ≃ₗ[W] D.M (i + j + 1) :=
  LinearEquiv.cast (M := D.M) (add_assoc i j 1).symm

/-- Reindexing by the Breuil–Kisin weight. -/
@[expose] def twist (i : ℤ) : Diagram W p where
  M j := D.M (i + j)
  t j := (D.t (i + j)).comp (D.shiftSucc i j).toLinearMap
  u j := (D.shiftSucc i j).symm.toLinearMap.comp (D.u (i + j))
  tu j x := by simp [D.tu]
  ut j x := by simp [D.ut]

variable {Z : Type v} [AddCommGroup Z] [Module W Z]

private theorem map_cast {a b : ℤ} (e : a = b) (g : ∀ i, D.M i →ₗ[W] Z) (x : D.M a) :
    g b (LinearEquiv.cast (M := D.M) (R := W) e x) = g a x := by
  subst b
  rfl

theorem map_shiftSucc (g : ∀ i, D.M i →ₗ[W] Z) (i j : ℤ) (x : D.M (i + (j + 1))) :
    g (i + j + 1) (D.shiftSucc i j x) = g (i + (j + 1)) x :=
  D.map_cast _ g x

theorem map_shiftSucc_symm (g : ∀ i, D.M i →ₗ[W] Z) (i j : ℤ) (x : D.M (i + j + 1)) :
    g (i + (j + 1)) ((D.shiftSucc i j).symm x) = g (i + j + 1) x := by
  rw [← map_shiftSucc, LinearEquiv.apply_symm_apply]

/-- Transport a family of linear maps from a twist back to the original indices. -/
def unshift (i : ℤ) (g : ∀ j, (D.twist i).M j →ₗ[W] Z) : ∀ j, D.M j →ₗ[W] Z :=
  Equiv.piCongrLeft (fun j ↦ D.M j →ₗ[W] Z) (Equiv.addLeft i) g

theorem unshift_apply (i : ℤ) (g : ∀ j, (D.twist i).M j →ₗ[W] Z) (j : ℤ) :
    D.unshift i g (i + j) = g j :=
  Equiv.piCongrLeft_apply_apply (fun j ↦ D.M j →ₗ[W] Z) (Equiv.addLeft i) g j

end TauCeti.Prismatic.Gauge.Diagram
