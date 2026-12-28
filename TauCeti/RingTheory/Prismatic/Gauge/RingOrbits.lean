/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingScale
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic

/-!
# Orbits over a field of characteristic p

On field-valued points of the special fibre the multiplicative group has
two free orbits and one orbit with full stabilizer. This computes the
orbits of the affine chart in Bhatt, Construction 3.3.1.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

/-- The two open strata and their common specialization. -/
inductive Stratum
  | deRham
  | hodgeTate
  | closed
  deriving DecidableEq

variable {W K : Type*} [CommRing W] [Field K] [Algebra W K] {p : ℕ}

local notation "Pt" => ReesRing W p →ₐ[W] K

open Classical in
/-- Determine which coordinates vanish. -/
def stratum (x : (Pt)) : Stratum :=
  if x (t W p) = 0 then
    if x (u W p) = 0 then .closed else .hodgeTate
  else .deRham

theorem stratum_eq_closed (x : (Pt)) :
    stratum x = .closed ↔ x (t W p) = 0 ∧ x (u W p) = 0 := by
  unfold stratum
  split_ifs <;> simp_all

@[simp]
theorem stratum_rescale (a : Kˣ) (x : (Pt)) : stratum (rescale a x) = stratum x := by
  unfold stratum
  rw [rescale_t, rescale_u]
  split_ifs <;> simp_all [mul_eq_zero]

theorem rescale_eq_self_iff (a : Kˣ) (x : (Pt)) :
    rescale a x = x ↔ a = 1 ∨ stratum x = .closed := by
  rw [stratum_eq_closed]
  constructor
  · intro h
    by_cases ha : a = 1
    · exact Or.inl ha
    right
    constructor
    · by_contra hx
      have hu := isUnit_iff_ne_zero.mpr hx
      exact ha ((existsUnique_rescale_t x x hu hu).unique h (rescale_one x))
    · by_contra hx
      have hu := isUnit_iff_ne_zero.mpr hx
      exact ha ((existsUnique_rescale_u x x hu hu).unique h (rescale_one x))
  · rintro (rfl | ⟨ht, hu⟩)
    · exact rescale_one x
    · exact hom_ext (by simp [ht]) (by simp [hu])

theorem exists_rescale_iff (x y : (Pt)) :
    (∃ a : Kˣ, rescale a x = y) ↔ stratum x = stratum y := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (stratum_rescale _ _).symm
  intro h
  by_cases hx : x (t W p) = 0
  · by_cases hu : x (u W p) = 0
    · obtain ⟨hy, hv⟩ := (stratum_eq_closed y).mp
        (h.symm.trans ((stratum_eq_closed x).mpr ⟨hx, hu⟩))
      exact ⟨1, (rescale_one x).trans (hom_ext (hx.trans hy.symm) (hu.trans hv.symm))⟩
    have hv : y (u W p) ≠ 0 := by
      intro hy
      by_cases e : y (t W p) = 0 <;> simp [stratum, hx, hu, hy, e] at h
    exact (existsUnique_rescale_u x y (isUnit_iff_ne_zero.mpr hu)
      (isUnit_iff_ne_zero.mpr hv)).exists
  have hy : y (t W p) ≠ 0 := by
    intro he
    by_cases e : y (u W p) = 0 <;> simp [stratum, hx, he, e] at h
  exact (existsUnique_rescale_t x y (isUnit_iff_ne_zero.mpr hx)
    (isUnit_iff_ne_zero.mpr hy)).exists

variable (W K p)

/-- Two points represent the same orbit if they differ by a unit. -/
def pointOrbit : Setoid (Pt) where
  r x y := ∃ a : Kˣ, rescale a x = y
  iseqv := ⟨fun x ↦ ⟨1, rescale_one x⟩, fun {_ _} h ↦
    (exists_rescale_iff _ _).mpr ((exists_rescale_iff _ _).mp h).symm,
    fun {_ _ _} h k ↦ (exists_rescale_iff _ _).mpr
      (((exists_rescale_iff _ _).mp h).trans ((exists_rescale_iff _ _).mp k))⟩

variable [CharP K p]

theorem stratum_surjective : Function.Surjective (stratum (W := W) (K := K) (p := p)) := by
  intro s
  cases s with
  | deRham =>
    exact ⟨lift p 1 0 (by rw [mul_zero, CharP.cast_eq_zero]), by simp [stratum]⟩
  | hodgeTate =>
    exact ⟨lift p 0 1 (by rw [zero_mul, CharP.cast_eq_zero]), by simp [stratum]⟩
  | closed =>
    exact ⟨lift p 0 0 (by rw [zero_mul, CharP.cast_eq_zero]), by simp [stratum]⟩

/-- The orbit set of the special fibre has exactly three elements. -/
def pointOrbitEquiv : Quotient (pointOrbit W K p) ≃ Stratum :=
  Equiv.ofBijective (Quotient.lift stratum (fun x y h ↦ (exists_rescale_iff x y).mp h)) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y => exact fun h ↦ Quotient.sound ((exists_rescale_iff x y).mpr h)
    · intro s
      obtain ⟨x, hx⟩ := stratum_surjective W K p s
      exact ⟨Quotient.mk _ x, hx⟩)

end TauCeti.Prismatic.Gauge
