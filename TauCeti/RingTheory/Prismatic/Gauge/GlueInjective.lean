/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueWitt
import Mathlib.RingTheory.WittVector.Complete

/-!
# Vanishing of equalizers outside the normalized weight

For any perfect characteristic-p coefficient ring, a solution of the
gluing equation on a line in index i different from the index of the
generator is divisible by every power of p. Witt coordinates then vanish.
-/

public section

namespace TauCeti.Prismatic.Gauge.line

variable {W : Type*} [CommRing W] {p : ℕ} {s i : ℤ} {σ : W ≃+* W} {a : Wˣ}

theorem pow_dvd_of_difference_eq_zero (hne : i ≠ s) {x : W}
    (hx : (gluing p s σ a).difference i x = 0) (n : ℕ) : (p : W) ^ n ∣ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul (m : ℤ) (hm : 0 < m) {y : W} (hy : (p : W) ^ n ∣ y) :
        (p : W) ^ (n + 1) ∣ (p : W) ^ m.toNat * y := by
      rw [pow_succ', mul_comm (p : W) ((p : W) ^ n), mul_comm _ y]
      exact mul_dvd_mul hy (dvd_pow_self _ (by omega))
    rcases lt_or_gt_of_ne hne with h | h
    · rw [difference_of_le p s σ a h.le, sub_eq_zero] at hx
      have he := map_dvd σ ih
      rw [map_pow, map_natCast] at he
      exact hx.symm ▸ hmul (s - i) (by omega) (dvd_mul_of_dvd_right he a.val)
    · rw [difference_of_ge p s σ a h.le, sub_eq_zero] at hx
      have hd := hmul (i - s) (by omega) ih
      rw [hx, a.isUnit.dvd_mul_left] at hd
      have he := map_dvd σ.symm hd
      rwa [map_pow, map_natCast, RingEquiv.symm_apply_apply] at he

/-- No nonzero ordinary equalizer class survives outside the generating index. -/
theorem witt_difference_injective (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] [PerfectRing k p] (a : (WittVector p k)ˣ) (hne : i ≠ s) :
    Function.Injective ((witt p k s a).difference i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : (gluing p s (WittVector.frobeniusEquiv p k) a).difference i x = 0 := by
    rw [difference_apply]
    rw [witt_difference] at hx
    exact hx
  apply WittVector.ext
  intro n
  rw [WittVector.zero_coeff]
  exact (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero x (n + 1)).mp
    (Ideal.mem_span_singleton.mpr (pow_dvd_of_difference_eq_zero hne he _)) n n.lt_succ_self

end TauCeti.Prismatic.Gauge.line
