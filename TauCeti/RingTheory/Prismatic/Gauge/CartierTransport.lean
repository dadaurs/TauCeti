/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierGroupoid
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Frobenius and scalar extension on Cartier–Witt divisors

Witt base change followed by any number of Frobenius pullbacks
preserves the Cartier–Witt condition. This gives a functor of the
groupoids of divisors, including the endofunctor in Bhatt,
*Prismatic F-gauges*, Remark 5.1.10.
-/

@[expose] public noncomputable section

namespace TauCeti.Prismatic.WCart

open TensorProduct Ideal

universe u

variable {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]

local notation "A" => WittVector p R
local notation "B" => WittVector p S

variable (σ : WittVector p R →+* WittVector p S)
  {I : Type*} [AddCommGroup I] [Module (WittVector p R) I]
  (α : I →ₗ[WittVector p R] WittVector p R)

/-- Extension of the line map along a morphism of Witt rings. -/
def extend : letI := σ.toAlgebra
    B ⊗[A] I →ₗ[B] B :=
  letI := σ.toAlgebra
  ((Algebra.linearMap A B).comp α).liftBaseChange B

theorem extend_tmul (b : B) (x : I) :
    letI := σ.toAlgebra
    extend σ α (b ⊗ₜ[A] x) = b * σ (α x) := by rfl

theorem range_extend :
    letI := σ.toAlgebra
    LinearMap.range (extend σ α) = Ideal.map σ (LinearMap.range α) := by
  let _ := σ.toAlgebra
  unfold extend
  rw [LinearMap.range_liftBaseChange]
  change span (Set.range (fun x ↦ σ (α x))) = span (σ '' Set.range α)
  rw [← Set.range_comp]
  rfl

variable (f : R →+* S) (n : ℕ)
  (he : σ = ((WittVector.frobenius : WittVector p S →+* WittVector p S) ^ n).comp
    (WittVector.map f))

include he in
/-- Witt base change and all iterates of Frobenius preserve the condition. -/
theorem IsCartierWitt.extend {α : I →ₗ[A] A} (h : IsCartierWitt α) :
    letI := σ.toAlgebra
    IsCartierWitt (WCart.extend σ α) := by
  let _ := σ.toAlgebra
  have hS : IsNilpotent (p : S) := by
    rw [← map_natCast f]
    exact h.nilpotent_p.map f
  refine (isCartierWitt_iff_map_range _ hS).mpr fun K _ _ _ g ↦ ?_
  have hgf : (WittVector.map (p := p) g).comp (WittVector.map f) =
      WittVector.map (g.comp f) := by
    ext x i
    rfl
  rw [range_extend, Ideal.map_map, he, ← RingHom.comp_assoc,
    WittVector.map_comp_frobenius_pow, RingHom.comp_assoc, hgf, ← Ideal.map_map,
    h.map_range (g.comp f), Ideal.map_span, Set.image_singleton, map_natCast]

namespace Divisor

open CategoryTheory

/-- Scalar extension of a divisor. -/
def change (he : σ = ((WittVector.frobenius : B →+* B) ^ n).comp (WittVector.map f))
    (D : Divisor p R) : Divisor p S :=
  letI := σ.toAlgebra
  { I := B ⊗[A] D.I
    α := extend σ D.α
    condition := D.condition.extend σ f n he }

/-- Scalar extension of all maps of divisors. -/
def changeFunctor (he : σ = ((WittVector.frobenius : B →+* B) ^ n).comp (WittVector.map f)) :
    Divisor p R ⥤ Divisor p S :=
  letI := σ.toAlgebra
  { obj := change σ f n he
    map := fun {D E} τ ↦ ⟨τ.val.baseChange B, by
      change (extend σ E.α).comp (τ.val.baseChange B) = extend σ D.α
      unfold extend
      rw [← LinearMap.liftBaseChange_comp, LinearMap.comp_assoc, τ.property]⟩
    map_id := fun _ ↦ Subtype.ext LinearMap.baseChange_id
    map_comp := fun _ _ ↦ Subtype.ext (LinearMap.baseChange_comp _ _) }

/-- Witt base change, on the groupoids of divisors. -/
def baseChange : Divisor p R ⥤ Divisor p S :=
  changeFunctor (WittVector.map f) f 0 rfl

/-- Pullback along Witt Frobenius. -/
def frobenius (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    Divisor p R ⥤ Divisor p R :=
  changeFunctor WittVector.frobenius (RingHom.id R) 1 (by
    rw [pow_one]
    have hid : WittVector.map (p := p) (RingHom.id R) = RingHom.id _ := by
      ext x i
      rfl
    rw [hid, RingHom.comp_id])

end Divisor

end TauCeti.Prismatic.WCart
