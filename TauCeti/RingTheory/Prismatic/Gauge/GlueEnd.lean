/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Basic
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# The ordinary ends of a gauge

The two maps in Bhatt, *Prismatic F-gauges*, Remark 4.2.8 come from
specializing at `t = 1` and `u = 1`. We use their ordinary linear colimits.
When a tail stabilizes, no commutation of a colimit with completion is needed
to identify this ordinary end with the stable module.
-/

public noncomputable section

universe u v

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type u} [CommRing W] {p : ℕ} (D : Diagram.{u, v} W p)

/-- A presentation of the colimit along the descending `t`-arrows. -/
structure TEnd (T : Type v) [AddCommGroup T] [Module W T] where
  /-- The structure maps from the homogeneous summands. -/
  ι (i : ℤ) : D.M i →ₗ[W] T
  step (i : ℤ) (x : D.M (i + 1)) : ι i (D.t i x) = ι (i + 1) x
  universal (Z : Type v) [AddCommGroup Z] [Module W Z]
    (g : ∀ i, D.M i →ₗ[W] Z) (hg : ∀ i x, g i (D.t i x) = g (i + 1) x) :
    ∃! f : T →ₗ[W] Z, ∀ i x, f (ι i x) = g i x

/-- A presentation of the colimit along the ascending `u`-arrows. -/
structure UEnd (U : Type v) [AddCommGroup U] [Module W U] where
  /-- The structure maps from the homogeneous summands. -/
  ι (i : ℤ) : D.M i →ₗ[W] U
  step (i : ℤ) (x : D.M i) : ι (i + 1) (D.u i x) = ι i x
  universal (Z : Type v) [AddCommGroup Z] [Module W Z]
    (g : ∀ i, D.M i →ₗ[W] Z) (hg : ∀ i x, g (i + 1) (D.u i x) = g i x) :
    ∃! f : U →ₗ[W] Z, ∀ i x, f (ι i x) = g i x

variable {D} {T U : Type v} [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U]

/-- On the t-end, the other operator acts by p. -/
theorem TEnd.ι_u (E : D.TEnd T) (i : ℤ) (x : D.M i) :
    E.ι (i + 1) (D.u i x) = p • E.ι i x := by
  rw [← E.step, D.tu, map_nsmul]

/-- On the u-end, the other operator acts by p. -/
theorem UEnd.ι_t (E : D.UEnd U) (i : ℤ) (x : D.M (i + 1)) :
    E.ι i (D.t i x) = p • E.ι (i + 1) x := by
  rw [← E.step, D.ut, map_nsmul]

variable {Z : Type v} [AddCommGroup Z] [Module W Z]

theorem TEnd.hom_ext (E : D.TEnd T) {f g : T →ₗ[W] Z}
    (h : ∀ i x, f (E.ι i x) = g (E.ι i x)) : f = g :=
  (E.universal Z (fun i ↦ g.comp (E.ι i))
    (fun i x ↦ congrArg g (E.step i x))).unique h (fun _ _ ↦ rfl)

theorem UEnd.hom_ext (E : D.UEnd U) {f g : U →ₗ[W] Z}
    (h : ∀ i x, f (E.ι i x) = g (E.ι i x)) : f = g :=
  (E.universal Z (fun i ↦ g.comp (E.ι i))
    (fun i x ↦ congrArg g (E.step i x))).unique h (fun _ _ ↦ rfl)

end TauCeti.Prismatic.Gauge.Diagram
