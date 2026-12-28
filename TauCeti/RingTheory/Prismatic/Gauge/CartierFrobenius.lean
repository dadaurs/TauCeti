/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierTransport
public import TauCeti.RingTheory.Prismatic.Gauge.CartierVerschiebung

/-!
# Frobenius carries Hodge–Tate divisors to the de Rham point

Every divisor in the Hodge–Tate locus, with no trivialization of its
source line assumed, has a canonical identification of its Frobenius
pullback with the de Rham point. The comparison is induced by division
by Verschiebung, using the identity F V = p.
-/

@[expose] public noncomputable section

namespace TauCeti.Prismatic.WCart.Divisor

open CategoryTheory WittVector TensorProduct

universe u

variable {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]

local notation "A" => WittVector p R
local notation "B" => WittVector p S

/-- A semilinear factorization of the structural map through a distinguished
generator induces an isomorphism after scalar extension. -/
def principalComparison (σ : A →+* B) (f : R →+* S) (n : ℕ)
    (he : σ = ((WittVector.frobenius : B →+* B) ^ n).comp (WittVector.map f))
    (D : Divisor p R) (h : IsNilpotent (p : S)) (d : B) (hd : IsDistinguishedWitt d)
    (g : D.I →ₛₗ[σ] B) (hg : ∀ i, σ (D.α i) = d * g i) :
    change σ f n he D ⟶ principal h d hd := by
  let _ := σ.toAlgebra
  let t : D.I →ₗ[A] B :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r i ↦ g.map_smulₛₗ r i }
  have ht : (LinearMap.mulLeft B d).comp (t.liftBaseChange B) = extend σ D.α := by
    unfold extend
    rw [LinearMap.comp_liftBaseChange]
    congr 1
    exact LinearMap.ext fun x ↦ (hg x).symm
  exact ⟨t.liftBaseChange B, ht⟩

variable (D : Divisor p R)

local notation "F" => (WittVector.frobenius : A →+* A)

theorem frobenius_eq_pow_one_map_id :
    F = (F ^ 1).comp (WittVector.map (RingHom.id R)) := by
  rw [pow_one]
  ext x i
  rfl

/-- The Frobenius pullback of a Hodge–Tate divisor is canonically
isomorphic to the de Rham point. -/
def frobeniusToDeRham (hD : IsHodgeTate D.α) :
    (frobenius p R).obj D ⟶ deRham D.condition.nilpotent_p := by
  let g := ((isHodgeTate_iff_existsUnique D.α).mp hD).choose
  have hg (i : D.I) : verschiebung (g i) = D.α i :=
    ((isHodgeTate_iff_existsUnique D.α).mp hD).choose_spec.1 i
  refine principalComparison F (RingHom.id R) 1 frobenius_eq_pow_one_map_id D
    D.condition.nilpotent_p p
    (isDistinguishedWitt_p D.condition.nilpotent_p) g fun i ↦ ?_
  rw [← hg, frobenius_verschiebung, mul_comm]

end TauCeti.Prismatic.WCart.Divisor
