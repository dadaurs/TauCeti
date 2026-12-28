/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierBaseChange
public import Mathlib.RingTheory.PicardGroup

/-!
# Trivialization of Cartier–Witt divisors over perfect fields

For an invertible source the image criterion is equivalent to the
existence of a unique identification with the de Rham divisor after
each perfect field base change. This gives the line-module form of
Bhatt, *Prismatic F-gauges*, Proposition 5.1.2 (1).
-/

public noncomputable section

open TensorProduct Ideal

universe u

namespace TauCeti.Prismatic.WCart

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
  {I : Type*} [AddCommGroup I] [Module (WittVector p R) I]
  (α : I →ₗ[WittVector p R] WittVector p R)

local notation "A" => WittVector p R

section Perfect

variable [CharP R p] [PerfectRing R p]

private theorem mul_p_injective : Function.Injective (fun x : A ↦ (p : A) * x) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply WittVector.eq_zero_of_p_mul_eq_zero
  rw [mul_comm, mul_sub]
  exact sub_eq_zero.mpr hxy

/-- Equality of the image with (p) yields a unique trivialization of the line. -/
theorem range_eq_span_p_iff_existsUnique [Module.Invertible (WittVector p R) I] :
    LinearMap.range α = span {(p : A)} ↔
      ∃! e : I ≃ₗ[A] A, ∀ i, α i = (p : A) * e i := by
  constructor
  · intro he
    let m := LinearMap.mulLeft A (p : A)
    have hm : Function.Injective m := mul_p_injective
    have hmr : LinearMap.range m = span {(p : A)} := by
      ext x
      rw [mem_span_singleton]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
    let e := (LinearEquiv.ofInjective m hm).trans (LinearEquiv.ofEq _ _ (hmr.trans he.symm))
    let g := e.symm.toLinearMap.comp α.rangeRestrict
    have hg : Function.Surjective g :=
      e.symm.surjective.comp α.surjective_rangeRestrict
    let t := LinearEquiv.ofBijective g (Module.Invertible.bijective_of_surjective hg)
    have ht : ∀ i, α i = (p : A) * t i := fun i ↦
      congrArg Subtype.val (e.apply_symm_apply (α.rangeRestrict i)).symm
    exact ⟨t, ht, fun e' he' ↦ LinearEquiv.ext fun i ↦
      mul_p_injective ((he' i).symm.trans (ht i))⟩
  · rintro ⟨e, he, _⟩
    ext x
    rw [mem_span_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, he i⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, by rw [he, e.apply_symm_apply]⟩

end Perfect

/-- A Cartier–Witt divisor on a line is uniquely identified with multiplication by
p at each perfect field point, and these identifications detect the condition. -/
theorem isCartierWitt_iff_existsUnique [Module.Invertible (WittVector p R) I]
    (h : IsNilpotent (p : R)) :
    IsCartierWitt α ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      (f : R →+* K), letI := (WittVector.map (p := p) f).toAlgebra
      ∃! e : WittVector p K ⊗[A] I ≃ₗ[WittVector p K] WittVector p K,
        ∀ i, pullback α f i = (p : WittVector p K) * e i := by
  rw [isCartierWitt_iff_map_range α h]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun f ↦ ?_
  let _ := (WittVector.map (p := p) f).toAlgebra
  rw [← range_pullback, range_eq_span_p_iff_existsUnique]

end TauCeti.Prismatic.WCart
