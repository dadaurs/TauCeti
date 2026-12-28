/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierBaseChange
public import TauCeti.RingTheory.PicardGroup.Contraction
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Rigidity on the closed points of a Witt ring

Let a map of Cartier–Witt divisors with invertible target line be given.
The annihilator of its cokernel maps onto the unit ideal by the zeroth
Witt component. This is the residue-field step in Bhatt's Lemma 5.1.5.
-/

public section

namespace TauCeti.Prismatic.WCart

open Ideal WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
  {I J : Type*} [AddCommGroup I] [Module (WittVector p R) I]
  [AddCommGroup J] [Module (WittVector p R) J] [Module.Invertible (WittVector p R) J]
  {α : I →ₗ[WittVector p R] WittVector p R} {β : J →ₗ[WittVector p R] WittVector p R}

local notation "A" => WittVector p R

private theorem exists_eval_ne_zero {K : Type*} [Field K] (f : R →+* K) :
    ∃ (ψ : Module.Dual A J) (y : J), f ((ψ y).coeff 0) ≠ 0 := by
  obtain ⟨s, hs⟩ := Module.Invertible.exists_finset_sum_apply_eq_one (R := A) (M := J)
  by_contra! he
  have h := congrArg (f.comp (WittVector.constantCoeff (p := p))) hs
  rw [map_sum, map_one, Finset.sum_eq_zero (fun q _ ↦ he q.1 q.2)] at h
  exact zero_ne_one h

/-- Evaluation on the image of the map detects every perfect field point. -/
theorem IsCartierWitt.exists_eval_ne_zero (ha : IsCartierWitt α) (hb : IsCartierWitt β)
    (τ : I →ₗ[A] J) (hτ : β.comp τ = α)
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (f : R →+* K) :
    ∃ (ψ : Module.Dual A J) (x : I), f ((ψ (τ x)).coeff 0) ≠ 0 := by
  obtain ⟨ψ, y, hy⟩ := WCart.exists_eval_ne_zero (J := J) (p := p) f
  obtain ⟨x, hx⟩ := ((image_eq_span_p_iff _).mp (ha.image_eq_span_p f)).2
  have hx' : f ((α x).coeff 1) ≠ 0 := hx
  have he : α x * ψ y = β y * ψ (τ x) := by
    have e := congrArg ψ (Module.Invertible.apply_smul_comm β (τ x) y)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    rw [← hτ]
    exact e
  have ha0 := isNilpotent_iff_eq_zero.mp ((ha.nilpotent x).map f)
  have hb0 := isNilpotent_iff_eq_zero.mp ((hb.nilpotent y).map f)
  refine ⟨ψ, x, fun h ↦ ?_⟩
  have he' := congrArg (fun z : A ↦ f (z.coeff 1)) he
  simp only [mul_coeff_one, map_add, map_mul, map_pow, map_natCast, ha0, hb0, h,
    CharP.cast_eq_zero, zero_pow hp.out.ne_zero, zero_mul, zero_add, add_zero] at he'
  exact mul_ne_zero (pow_ne_zero _ hy) hx' he'

/-- The zeroth component of the cokernel annihilator is the unit ideal. -/
theorem IsCartierWitt.constantCoeff_cokernel (ha : IsCartierWitt α) (hb : IsCartierWitt β)
    (τ : I →ₗ[A] J) (hτ : β.comp τ = α) :
    Ideal.map WittVector.constantCoeff ((LinearMap.range τ).colon Set.univ) = ⊤ := by
  have hs : span (Set.range (fun q : Module.Dual A J × I ↦ (q.1 (τ q.2)).coeff 0)) = ⊤ := by
    refine (span_range_eq_top_iff_perfect_points ha.nilpotent_p _).mpr fun K _ _ _ f ↦ ?_
    obtain ⟨ψ, x, hx⟩ := ha.exists_eval_ne_zero hb τ hτ f
    exact ⟨(ψ, x), hx⟩
  apply top_unique
  rw [← hs, span_le]
  rintro _ ⟨⟨ψ, x⟩, rfl⟩
  refine Ideal.mem_map_of_mem _ (x := ψ (τ x)) (Submodule.mem_colon.mpr fun y _ ↦ ?_)
  exact ⟨ψ y • x, by rw [map_smul, Module.Invertible.apply_smul_comm ψ y (τ x)]⟩

end TauCeti.Prismatic.WCart
