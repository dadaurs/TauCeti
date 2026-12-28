/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierBaseChange
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The local criterion for Cartier–Witt divisors

For a cover by principal opens trivializing the Witt line, the
Cartier–Witt condition can be checked on one generator per open.
This is the Zariski criterion in Bhatt, *Prismatic F-gauges*,
Proposition 5.1.2.
-/

public section

open Ideal

namespace TauCeti.Prismatic.WCart

universe u

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
  {I : Type*} [AddCommGroup I] [Module (WittVector p R) I]
  (α : I →ₗ[WittVector p R] WittVector p R)

local notation "A" => WittVector p R

/-- In a chosen trivialization the condition is exactly distinguishedness. -/
theorem isCartierWitt_iff_generator (h : IsNilpotent (p : R)) (e : A ≃ₗ[A] I) :
    IsCartierWitt α ↔ IsDistinguishedWitt (α (e 1)) := by
  have hα : LinearMap.range α = LinearMap.range (LinearMap.mulLeft A (α (e 1))) := by
    have he : α.comp e.toLinearMap = LinearMap.mulLeft A (α (e 1)) := by
      apply LinearMap.ext
      intro x
      change α (e x) = α (e 1) * x
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    rw [← he, LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective,
      Submodule.map_top]
  rw [← isCartierWitt_ofElement_iff h, isCartierWitt_iff_map_range α h, hα,
    isCartierWitt_iff_map_range _ h]

variable {ι : Type*} (s : ι → R)

local notation "baseMap" i => algebraMap R (Localization.Away (s i))

/-- Descent of the condition from a cover by principal opens. -/
theorem isCartierWitt_iff_away (h : IsNilpotent (p : R)) (hs : span (Set.range s) = ⊤) :
    IsCartierWitt α ↔ ∀ i, letI := (WittVector.map (p := p) (baseMap i)).toAlgebra
      IsCartierWitt (pullback α (baseMap i)) := by
  refine ⟨fun ha i ↦ ha.pullback _, fun ha ↦ ?_⟩
  refine (isCartierWitt_iff_map_range _ h).mpr fun K _ _ _ g ↦ ?_
  obtain ⟨i, hi⟩ := (span_range_eq_top_iff_perfect_points h s).mp hs K g
  let _ := (WittVector.map (p := p) (baseMap i)).toAlgebra
  let φ : Localization.Away (s i) →+* K :=
    IsLocalization.Away.lift (s i) (isUnit_iff_ne_zero.mpr hi)
  have he : (WittVector.map (p := p) φ).comp (WittVector.map (baseMap i)) = WittVector.map g := by
    ext x n
    exact IsLocalization.Away.lift_eq (s i) (isUnit_iff_ne_zero.mpr hi) (x.coeff n)
  have ht := (ha i).map_range φ
  rw [range_pullback, Ideal.map_map, he] at ht
  exact ht

/-- Each chosen generator of a trivializing principal cover must be distinguished,
and these conditions suffice to give a Cartier–Witt divisor. -/
theorem isCartierWitt_iff_distinguished_away (h : IsNilpotent (p : R))
    (hs : span (Set.range s) = ⊤)
    (e : ∀ i, letI := (WittVector.map (p := p) (baseMap i)).toAlgebra
      let B := WittVector p (Localization.Away (s i))
      B ≃ₗ[B] TensorProduct A B I) :
    IsCartierWitt α ↔ ∀ i, letI := (WittVector.map (p := p) (baseMap i)).toAlgebra
      IsDistinguishedWitt (pullback α (baseMap i) (e i 1)) := by
  rw [isCartierWitt_iff_away α s h hs]
  refine forall_congr' fun i ↦ ?_
  let _ := (WittVector.map (p := p) (baseMap i)).toAlgebra
  have h' : IsNilpotent (p : Localization.Away (s i)) := by
    rw [← map_natCast (baseMap i)]
    exact h.map _
  exact isCartierWitt_iff_generator _ h' (e i)

end TauCeti.Prismatic.WCart
