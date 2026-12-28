/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierLine
import TauCeti.RingTheory.Perfect.Basic

/-!
# Cartier–Witt divisors on a perfect test ring

The coordinate conditions identify the image with the principal ideal
(p), even without a field hypothesis. Hence a Cartier–Witt divisor is
uniquely trivialized by multiplication by p over the whole test ring.
-/

public section

namespace TauCeti.Prismatic.WCart

open Ideal WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
  {I : Type*} [AddCommGroup I] [Module (WittVector p R) I]
  {α : I →ₗ[WittVector p R] WittVector p R}

local notation "A" => WittVector p R

/-- Over any perfect algebra, the image is the full de Rham ideal (p). -/
theorem IsCartierWitt.range_eq_span_p (h : IsCartierWitt α) :
    LinearMap.range α = span {(p : A)} := by
  have := isReduced_of_perfectRing R p
  have hle : LinearMap.range α ≤ span {(p : A)} := by
    rintro _ ⟨i, rfl⟩
    exact (mem_span_p_iff_coeff_zero_eq_zero _).mpr
      (isNilpotent_iff_eq_zero.mp (h.nilpotent i))
  let J : Ideal A := Submodule.comap (LinearMap.mulRight A (p : A)) (LinearMap.range α)
  have hj : J = ⊤ := by
    apply WittVector.map_constantCoeff_eq_top_iff.mp
    apply top_unique
    rw [← h.generates, span_le]
    rintro _ ⟨i, rfl⟩
    have hi : α i ∈ span {(p : A)} := hle (LinearMap.mem_range_self _ i)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hi
    have ha' : a ∈ J := ⟨i, ha.symm⟩
    change (α i).coeff 1 ∈ Ideal.map constantCoeff J
    rw [← ha, mul_charP_coeff_succ a 0]
    exact Ideal.pow_mem_of_mem _ (Ideal.mem_map_of_mem constantCoeff ha') _ hp.out.pos
  refine le_antisymm hle ?_
  rw [span_singleton_le_iff_mem]
  have : (1 : A) ∈ J := hj.symm ▸ Submodule.mem_top
  change (1 : A) * p ∈ LinearMap.range α at this
  rwa [one_mul] at this

theorem isCartierWitt_iff_range_eq_span_p :
    IsCartierWitt α ↔ LinearMap.range α = span {(p : A)} := by
  refine ⟨IsCartierWitt.range_eq_span_p, fun he ↦ ?_⟩
  have h : IsNilpotent (p : R) := by rw [CharP.cast_eq_zero R p]; exact ⟨1, pow_one _⟩
  refine (isCartierWitt_iff_map_range α h).mpr fun K _ _ _ f ↦ ?_
  rw [he, Ideal.map_span, Set.image_singleton, map_natCast]

/-- Over a perfect test ring, every Cartier–Witt divisor admits a
unique identification with multiplication by p. -/
theorem IsCartierWitt.existsUnique_trivialization [Module.Invertible (WittVector p R) I]
    (h : IsCartierWitt α) :
    ∃! e : I ≃ₗ[A] A, ∀ i, α i = (p : A) * e i :=
  (range_eq_span_p_iff_existsUnique _).mp h.range_eq_span_p

/-- The section of any Cartier–Witt divisor over a perfect ring is regular. -/
theorem IsCartierWitt.injective [Module.Invertible (WittVector p R) I]
    (h : IsCartierWitt α) : Function.Injective α := by
  obtain ⟨e, he, _⟩ := h.existsUnique_trivialization
  intro x y hxy
  apply e.injective
  apply sub_eq_zero.mp
  apply WittVector.eq_zero_of_p_mul_eq_zero
  rw [mul_comm, mul_sub, ← he, ← he, hxy, sub_self]

end TauCeti.Prismatic.WCart
