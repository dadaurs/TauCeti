/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierGroupoid
public import TauCeti.RingTheory.Prismatic.Gauge.CartierPerfect

/-!
# The de Rham and Hodge–Tate sections

Bhatt, *Prismatic F-gauges*, Example 5.1.4. The two sections agree in
characteristic p and cannot be isomorphic if p is nonzero in the base.
Over a perfect base the groupoid is contractible.
-/

public noncomputable section

namespace TauCeti.Prismatic.WCart.Divisor

open CategoryTheory WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (h : IsNilpotent (p : R))

local notation "A" => WittVector p R

/-- A morphism from the de Rham section to the Hodge–Tate section
forces the base to be killed by p. -/
theorem p_eq_zero_of_hom (f : deRham h ⟶ hodgeTate h) : (p : R) = 0 := by
  let x : A := f.val (1 : A)
  have he : verschiebung (1 : A) * x = (p : A) * 1 :=
    LinearMap.congr_fun f.property (1 : A)
  have he' := congrArg (WittVector.constantCoeff (p := p)) he
  rw [map_mul, mul_one, map_natCast, constantCoeff_apply, verschiebung_coeff_zero, zero_mul] at he'
  exact he'.symm

/-- The de Rham and Hodge–Tate sections agree in characteristic p. -/
theorem deRham_eq_hodgeTate [CharP R p] : deRham h = hodgeTate h := by
  have he : verschiebung (1 : A) = p := by
    simpa only [map_one, one_mul] using verschiebung_frobenius (1 : A)
  unfold deRham hodgeTate
  congr 1
  exact he.symm

/-- The canonical morphism to the de Rham divisor on a perfect ring. -/
def toDeRham [CharP R p] [PerfectRing R p] (D : Divisor p R) : D ⟶ deRham h := by
  let e := D.condition.existsUnique_trivialization.choose
  refine ⟨e.toLinearMap, LinearMap.ext fun i ↦ ?_⟩
  exact (D.condition.existsUnique_trivialization.choose_spec.1 i).symm

/-- On a perfect ring there is a unique morphism between any two divisors. -/
@[instance_reducible]
def uniqueHom [CharP R p] [PerfectRing R p] (D E : Divisor p R) : Unique (D ⟶ E) where
  default := toDeRham D.condition.nilpotent_p D ≫ inv (toDeRham D.condition.nilpotent_p E)
  uniq f := by
    let g := toDeRham D.condition.nilpotent_p D ≫ inv (toDeRham D.condition.nilpotent_p E)
    change f = g
    refine Subtype.ext (LinearMap.ext fun i ↦ E.condition.injective ?_)
    exact (LinearMap.congr_fun f.property i).trans (LinearMap.congr_fun g.property i).symm

end TauCeti.Prismatic.WCart.Divisor
