/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Glue
import Mathlib.Data.Int.Init

/-!
# The two specializations of a shifted rank-one gauge

A generator in filtration index s (internal degree −s) gives the line
`O(s)` of Bhatt, *Prismatic F-gauges*, §3.4. Its restriction to either
open is free of rank one. We prove both colimit properties over an
arbitrary commutative ring by evaluating a cocone at the generator.
-/

public noncomputable section

universe u

namespace TauCeti.Prismatic.Gauge

variable (W : Type u) [CommRing W] (p : ℕ) (s : ℤ)

/-- The shifted free rank-one diagram with its generator at index s. -/
abbrev line : Diagram W p where
  M _ := W
  t i := if i < s then LinearMap.id else p • LinearMap.id
  u i := if i < s then p • LinearMap.id else LinearMap.id
  tu i x := by split <;> simp
  ut i x := by split <;> simp

namespace line

variable {W p s}

theorem t_apply (i : ℤ) (x : W) :
    (line W p s).t i x = if i < s then x else p • x := by
  by_cases h : i < s <;> simp [line, h]

theorem u_apply (i : ℤ) (x : W) :
    (line W p s).u i x = if i < s then p • x else x := by
  by_cases h : i < s <;> simp [line, h]

variable (W p s)

/-- The specialization at `t = 1`. -/
def tEnd : (line W p s).TEnd W where
  ι i := p ^ (i - s).toNat • LinearMap.id
  step i x := by
    change p ^ (i - s).toNat • ((line W p s).t i x : W) = p ^ (i + 1 - s).toNat • (x : W)
    rw [t_apply]
    split
    · rw [show (i - s).toNat = (i + 1 - s).toNat by omega]
    · rw [show (i + 1 - s).toNat = (i - s).toNat + 1 by omega, pow_succ, mul_smul]
  universal Z _ _ g hg := by
    change (∀ i (x : W), g i ((line W p s).t i x) = g (i + 1) x) at hg
    refine ⟨g s, ?_, fun f hf ↦ ?_⟩
    · intro i
      change ∀ x : W, g s (p ^ (i - s).toNat • x) = g i x
      induction i using Int.inductionOn' _ s with
      | zero => simp
      | succ i hi ih =>
        intro x
        rw [← hg, t_apply, ite_eq_right (not_lt.mpr hi), ← ih,
          show (i + 1 - s).toNat = (i - s).toNat + 1 by omega, pow_succ, mul_smul]
      | pred i hi ih =>
        intro x
        have h := hg (i - 1) x
        rw [t_apply, ite_eq_left (by omega), sub_add_cancel] at h
        rw [h, ← ih, show (i - 1 - s).toNat = (i - s).toNat by omega]
    · apply LinearMap.ext
      intro x
      have h := hf s x
      change f (p ^ (s - s).toNat • x) = g s x at h
      simpa using h

/-- The specialization at `u = 1`. -/
def uEnd : (line W p s).UEnd W where
  ι i := p ^ (s - i).toNat • LinearMap.id
  step i x := by
    change p ^ (s - (i + 1)).toNat • ((line W p s).u i x : W) = p ^ (s - i).toNat • (x : W)
    rw [u_apply]
    split
    · rw [show (s - i).toNat = (s - (i + 1)).toNat + 1 by omega, pow_succ, mul_smul]
    · rw [show (s - (i + 1)).toNat = (s - i).toNat by omega]
  universal Z _ _ g hg := by
    change (∀ i (x : W), g (i + 1) ((line W p s).u i x) = g i x) at hg
    refine ⟨g s, ?_, fun f hf ↦ ?_⟩
    · intro i
      change ∀ x : W, g s (p ^ (s - i).toNat • x) = g i x
      induction i using Int.inductionOn' _ s with
      | zero => simp
      | succ i hi ih =>
        intro x
        have h := hg i x
        rw [u_apply, ite_eq_right (not_lt.mpr hi)] at h
        rw [h, ← ih, show (s - (i + 1)).toNat = (s - i).toNat by omega]
      | pred i hi ih =>
        intro x
        have h := hg (i - 1) x
        rw [u_apply, ite_eq_left (by omega), sub_add_cancel] at h
        rw [← h, ← ih, show (s - (i - 1)).toNat = (s - i).toNat + 1 by omega,
          pow_succ, mul_smul]
    · apply LinearMap.ext
      intro x
      have h := hf s x
      change f (p ^ (s - s).toNat • x) = g s x at h
      simpa using h

theorem tEnd_ι (i : ℤ) (x : W) :
    (tEnd W p s).ι i x = (p : W) ^ (i - s).toNat * x := by
  change p ^ (i - s).toNat • x = _
  rw [nsmul_eq_mul, Nat.cast_pow]

theorem uEnd_ι (i : ℤ) (x : W) :
    (uEnd W p s).ι i x = (p : W) ^ (s - i).toNat * x := by
  change p ^ (s - i).toNat • x = _
  rw [nsmul_eq_mul, Nat.cast_pow]

end line

end TauCeti.Prismatic.Gauge
