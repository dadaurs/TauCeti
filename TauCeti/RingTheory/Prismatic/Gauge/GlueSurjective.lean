/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueInjective
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Surjective
import Mathlib.RingTheory.WittVector.Complete

/-!
# Bijective differences outside the generating weight

Modulo p, one of the two terms of the rank-one difference vanishes
and the other is invertible. Successive approximation gives surjectivity
over a p-adically complete ring. Together with the Witt-coordinate
argument this gives bijectivity for the Witt lines.
-/

public section

namespace TauCeti.Prismatic.Gauge.line

variable {W : Type*} [CommRing W] {p : ℕ} {s i : ℤ} (σ : W ≃+* W) (a : Wˣ)

/-- Surjectivity needs completeness, but no regularity of p. -/
theorem difference_surjective [IsAdicComplete (Ideal.span {(p : W)}) W] (hne : i ≠ s) :
    Function.Surjective ((gluing p s σ a).difference i) := by
  apply AddMonoidHom.surjective_of_forall_exists_sub_eq_smul
    (a := (p : W)) (b := (p : W))
  · intro x
    exact Diagram.Gluing.difference_smul _ _ (map_natCast σ p) x
  intro y
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨y, ?_⟩
    rw [difference_of_le p s σ a h.le, sub_sub_cancel]
    change (p : W) ∣ _
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · obtain ⟨x, hx⟩ := (gluing p s σ a).τ.surjective (-y)
    rw [gluing_apply] at hx
    refine ⟨x, ?_⟩
    rw [difference_of_ge p s σ a h.le, hx, sub_neg_eq_add, add_comm _ y, sub_add_cancel_left]
    change (p : W) ∣ _
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)

/-- At all other weights the difference on a Witt line is an additive bijection. -/
theorem witt_difference_bijective (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] [PerfectRing k p] (a : (WittVector p k)ˣ) (hne : i ≠ s) :
    Function.Bijective ((witt p k s a).difference i) := by
  refine ⟨witt_difference_injective p k a hne, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := difference_surjective (p := p) (WittVector.frobeniusEquiv p k) a hne y
  refine ⟨x, ?_⟩
  rw [witt_difference]
  rw [difference_apply] at hx
  exact hx

end TauCeti.Prismatic.Gauge.line
