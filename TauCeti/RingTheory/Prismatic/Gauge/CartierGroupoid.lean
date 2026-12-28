/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierRigidity
public import Mathlib.CategoryTheory.Groupoid

/-!
# The groupoid of Cartier–Witt divisors

This is the value at an ordinary ring of the groupoid in Bhatt,
*Prismatic F-gauges*, Definition 5.1.3. Morphisms are linear maps over
the Witt ring commuting with the structure maps. Their inverses exist by
rigidity. The Hodge–Tate and de Rham points are defined by multiplication
by V(1) and p respectively.
-/

@[expose] public section

namespace TauCeti.Prismatic.WCart

open CategoryTheory WittVector

universe u

/-- An invertible Witt module equipped with a Cartier–Witt structure map. -/
structure Divisor (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] where
  /-- The line over the Witt ring. -/
  I : Type u
  [add : AddCommGroup I]
  [mod : Module (WittVector p R) I]
  [line : Module.Invertible (WittVector p R) I]
  /-- Structure map of the generalized divisor. -/
  α : I →ₗ[WittVector p R] WittVector p R
  /-- The Cartier–Witt condition on the structure map. -/
  condition : IsCartierWitt α

attribute [instance] Divisor.add Divisor.mod Divisor.line

namespace Divisor

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "A" => WittVector p R

/-- Linear maps over the common target of the divisors. -/
abbrev Hom (D E : Divisor p R) := {τ : D.I →ₗ[A] E.I // E.α.comp τ = D.α}

/-- The underlying linear equivalence of a morphism, by rigidity. -/
noncomputable def equiv {D E : Divisor p R} (f : Hom D E) : D.I ≃ₗ[A] E.I :=
  LinearEquiv.ofBijective f.val (D.condition.bijective E.condition f.val f.property)

/-- Inverse induced by rigidity. -/
noncomputable def inverse {D E : Divisor p R} (f : Hom D E) : Hom E D := by
  refine ⟨(equiv f).symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  change D.α ((equiv f).symm x) = E.α x
  rw [← f.property, LinearMap.comp_apply]
  exact congrArg E.α ((equiv f).apply_symm_apply x)

noncomputable instance : Groupoid (Divisor p R) where
  Hom := Hom
  id _ := ⟨LinearMap.id, rfl⟩
  comp f g := ⟨g.val.comp f.val, by rw [← LinearMap.comp_assoc, g.property, f.property]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv := inverse
  inv_comp f := Subtype.ext (LinearMap.ext (fun x ↦ (equiv f).apply_symm_apply x))
  comp_inv f := Subtype.ext (LinearMap.ext (fun x ↦ (equiv f).symm_apply_apply x))

/-- The divisor determined by a distinguished generator. -/
noncomputable def principal (h : IsNilpotent (p : R)) (x : A)
    (hx : IsDistinguishedWitt x) : Divisor p R where
  I := A
  α := LinearMap.mulLeft A x
  condition := (isCartierWitt_ofElement_iff h x).mpr hx

/-- The de Rham point, given by p. -/
noncomputable def deRham (h : IsNilpotent (p : R)) : Divisor p R :=
  principal h p (isDistinguishedWitt_p h)

/-- The Hodge–Tate point, given by V(1). -/
noncomputable def hodgeTate (h : IsNilpotent (p : R)) : Divisor p R :=
  principal h (verschiebung 1) isDistinguishedWitt_verschiebung_one

end Divisor

end TauCeti.Prismatic.WCart
