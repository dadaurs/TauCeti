/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueEnd
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Frobenius gluing and its difference map

The gluing in Bhatt, *Prismatic F-gauges*, Remarks 4.2.4 and 4.2.8 goes
from the Frobenius pullback of the u-end to the t-end. For an automorphism
of the coefficient ring, we express it as a semilinear equivalence. We
compute the additive difference map in each index, as in Remark 4.3.5.
The constructions concern ordinary colimits of modules.
-/

public noncomputable section

universe u v

namespace TauCeti.Prismatic.Gauge.Diagram

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {W : Type u} [CommRing W] {p : ℕ} (D : Diagram.{u, v} W p) (σ : W ≃+* W)

/-- Algebraic gluing of a gauge along an automorphism of its coefficient ring. -/
structure Gluing (T U : Type v) [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U] where
  /-- The underlying module on the t-chart. -/
  tEnd : D.TEnd T
  /-- The underlying module on the u-chart. -/
  uEnd : D.UEnd U
  /-- The semilinear gluing from the u-end to the t-end. -/
  τ : U ≃ₛₗ[(σ : W →+* W)] T

namespace Gluing

variable {D σ} {T U : Type v} [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U]
  (G : D.Gluing σ T U)

/-- The semilinear map from the i-th term through the u-end to the t-end. -/
def dividedFrobenius (i : ℤ) : D.M i →ₛₗ[(σ : W →+* W)] T :=
  G.τ.toLinearMap.comp (G.uEnd.ι i)

theorem dividedFrobenius_apply (i : ℤ) (x : D.M i) :
    G.dividedFrobenius i x = G.τ (G.uEnd.ι i x) := by rfl

theorem dividedFrobenius_u (i : ℤ) (x : D.M i) :
    G.dividedFrobenius (i + 1) (D.u i x) = G.dividedFrobenius i x := by
  rw [dividedFrobenius_apply, G.uEnd.step, dividedFrobenius_apply]

theorem dividedFrobenius_t (i : ℤ) (x : D.M (i + 1)) :
    G.dividedFrobenius i (D.t i x) = p • G.dividedFrobenius (i + 1) x := by
  rw [dividedFrobenius_apply, G.uEnd.ι_t, map_nsmul, dividedFrobenius_apply]

/-- The map whose equalizer with zero computes the ordinary gluing condition
at index i. It is additive since the second term is semilinear. -/
def difference (i : ℤ) : D.M i →+ T :=
  (G.tEnd.ι i).toAddMonoidHom - (G.dividedFrobenius i).toAddMonoidHom

theorem difference_apply (i : ℤ) (x : D.M i) :
    G.difference i x = G.tEnd.ι i x - G.τ (G.uEnd.ι i x) := by rfl

theorem difference_t (i : ℤ) (x : D.M (i + 1)) :
    G.difference i (D.t i x) = G.tEnd.ι (i + 1) x - p • G.dividedFrobenius (i + 1) x := by
  rw [difference_apply, G.tEnd.step, ← dividedFrobenius_apply, G.dividedFrobenius_t]

theorem difference_u (i : ℤ) (x : D.M i) :
    G.difference (i + 1) (D.u i x) = p • G.tEnd.ι i x - G.dividedFrobenius i x := by
  rw [difference_apply, G.tEnd.ι_u, G.uEnd.step, dividedFrobenius_apply]

theorem difference_smul (i : ℤ) {a : W} (ha : σ a = a) (x : D.M i) :
    G.difference i (a • x) = a • G.difference i x := by
  rw [difference_apply, map_smul, map_smul, map_smulₛₗ, show (σ : W →+* W) a = a from ha,
    difference_apply, smul_sub]

theorem mem_ker_difference_iff (i : ℤ) (x : D.M i) :
    x ∈ (G.difference i).ker ↔ G.tEnd.ι i x = G.τ (G.uEnd.ι i x) := by
  rw [AddMonoidHom.mem_ker, difference_apply, sub_eq_zero]

end Gluing

end TauCeti.Prismatic.Gauge.Diagram
