/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierSharp
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# The modified Witt module of a gauge coordinate

We construct the pushout of the inclusion of the Frobenius kernel
along multiplication by u, as in Bhatt, *Prismatic F-gauges*,
Construction 3.3.2 and Example 5.2.6. This is a pushout of modules on
points. No surjectivity of Frobenius on points is assumed.
-/

@[expose] public noncomputable section

namespace TauCeti.Prismatic.WCart

open WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (u : R)

local notation "A" => WittVector p R
local notation "K" => sharp p R

/-- Relations identifying the two images of the Frobenius kernel. -/
def relations (p : ℕ) [Fact p.Prime] (u : R) :
    Submodule (WittVector p R) (WittVector p R × sharp p R) :=
  LinearMap.range ((sharp p R).subtype.prod (-(sharp.action p R u)))

/-- The pointwise pushout model of the modified module Mᵤ. -/
abbrev Modified (p : ℕ) [Fact p.Prime] (u : R) :=
  (WittVector p R × sharp p R) ⧸ relations p u

namespace Modified

/-- Upper vertical map in diagram (3.3.2). -/
def ofWitt (p : ℕ) [Fact p.Prime] (u : R) :
    WittVector p R →ₗ[WittVector p R] Modified p u :=
  (relations p u).mkQ.comp (LinearMap.inl _ _ _)

/-- Inclusion of the modified copy of the Frobenius kernel. -/
def ofSharp (p : ℕ) [Fact p.Prime] (u : R) :
    sharp p R →ₗ[WittVector p R] Modified p u :=
  (relations p u).mkQ.comp (LinearMap.inr _ _ _)

/-- The left square of the pushout commutes. -/
theorem ofWitt_coe (x : K) :
    ofWitt p u x.val = ofSharp p u (teichmuller p u • x) := by
  apply sub_eq_zero.mp
  change (relations p u).mkQ (x.val, 0) - (relations p u).mkQ (0, teichmuller p u • x) = 0
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨x, ?_⟩
  change (x.val, -(teichmuller p u • x)) = _
  simp

theorem ofSharp_injective : Function.Injective (ofSharp p u) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change (relations p u).mkQ (0, x) = 0 at hx
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y, hy⟩ := hx
  have hy0 : y = 0 := Subtype.ext (congrArg Prod.fst hy)
  have hyx : -(sharp.action p R u y) = x := congrArg Prod.snd hy
  rw [hy0, map_zero, neg_zero] at hyx
  exact hyx.symm

theorem exists_rep (z : Modified p u) :
    ∃ (x : A) (y : K), z = ofWitt p u x + ofSharp p u y := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (relations p u).mkQ_surjective z
  refine ⟨x, y, ?_⟩
  change (relations p u).mkQ (x, y) =
    (relations p u).mkQ (x, 0) + (relations p u).mkQ (0, y)
  rw [← map_add]
  simp

variable {M : Type*} [AddCommGroup M] [Module (WittVector p R) M]
  (f : WittVector p R →ₗ[WittVector p R] M) (g : sharp p R →ₗ[WittVector p R] M)

/-- The induced map from the pushout. -/
def desc (h : ∀ x : K, f x.val = g (teichmuller p u • x)) :
    Modified p u →ₗ[A] M :=
  (relations p u).liftQ (f.coprod g) (by
    rintro _ ⟨x, rfl⟩
    change f x.val + g (-(teichmuller p u • x)) = 0
    rw [map_neg, h, add_neg_cancel])

variable (h : ∀ x : sharp p R, f x.val = g (teichmuller p u • x))

@[simp]
theorem desc_ofWitt (x : A) : desc u f g h (ofWitt p u x) = f x := by
  change f x + g 0 = f x
  rw [map_zero, add_zero]

@[simp]
theorem desc_ofSharp (x : K) : desc u f g h (ofSharp p u x) = g x := by
  change f 0 + g x = g x
  rw [map_zero, zero_add]

/-- Uniqueness in the pushout universal property. -/
theorem hom_ext {a b : Modified p u →ₗ[A] M}
    (hw : ∀ x, a (ofWitt p u x) = b (ofWitt p u x))
    (hk : ∀ y, a (ofSharp p u y) = b (ofSharp p u y)) : a = b := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, y, rfl⟩ := exists_rep u z
  rw [map_add, map_add, hw, hk]

end Modified

end TauCeti.Prismatic.WCart
