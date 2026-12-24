/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic

/-!
# The point of the valuation spectrum of a homomorphism to a valuation domain

A valuation domain `V` has a canonical point `ofValuationRing V` in its valuation spectrum, for
which `x` is at most `y` when `y` divides `x`. So a ring homomorphism `ψ : A →+* V` has a point
`comap ψ (ofValuationRing V)` of `Spv A`, which is at most one on every element of `A`.
Conversely, every point of `Spv A` that is at most one everywhere arises in this way: it extends
to the fraction field of the quotient of `A` by its support, and `A` maps to the valuation
subring of that field.

## Main definitions

* `TauCeti.ValuationSpectrum.ofValuationRing`: the point of the valuation spectrum of a
  valuation domain, given by divisibility.

## Main results

* `TauCeti.ValuationSpectrum.comap_subtype_valuationSubring`: the point of the valuation subring
  of a point of the valuation spectrum of a field is the restriction of that point.
* `TauCeti.ValuationSpectrum.vle_one_comap_ofValuationRing`: the point of a homomorphism to a
  valuation domain is at most one everywhere.
* `TauCeti.ValuationSpectrum.exists_comap_ofValuationRing_eq`: a point of `Spv A` that is at
  most one everywhere is the point of a homomorphism to a valuation domain.
-/

public section

universe u

namespace TauCeti.ValuationSpectrum

section ValuationRing

variable (V : Type*) [CommRing V] [IsDomain V] [ValuationRing V]

/-- The point of the valuation spectrum of a valuation domain `V` given by divisibility:
`x` is at most `y` when `y` divides `x`. -/
def ofValuationRing : Spv V :=
  ⟨{ vle x y := y ∣ x
     vle_total x y := ValuationRing.dvd_total y x
     vle_trans hxy hyz := dvd_trans hyz hxy
     vle_add hxz hyz := dvd_add hxz hyz
     mul_vle_mul_left h z := mul_dvd_mul_right h z
     vle_mul_cancel hz h := by
       refine (mul_dvd_mul_iff_right fun h0 ↦ hz ?_).mp h
       rw [h0]
     not_vle_one_zero h := zero_ne_one (zero_dvd_iff.mp h).symm
     vle_mul_comm {x y} := (mul_comm y x).dvd }⟩

variable {V}

/-- The point of a valuation domain compares by divisibility. -/
@[simp]
theorem vle_ofValuationRing {x y : V} : (ofValuationRing V).toValuativeRel.vle x y ↔ y ∣ x :=
  Iff.rfl

end ValuationRing

section Field

variable {K : Type*} [Field K]

/-- The point of a valuation subring of a field, defined by divisibility, is the restriction
of the point of the field with that valuation subring. -/
theorem comap_subtype_valuationSubring (w : Spv K) :
    comap w.valuation.valuationSubring.subtype w =
      ofValuationRing w.valuation.valuationSubring := by
  refine ext' fun x y ↦ ?_
  rw [comap_vle, vle_ofValuationRing, ← valuation_le_iff]
  exact (Valuation.integer.integers w.valuation).le_iff_dvd

end Field

section TestMap

variable {A : Type u} [CommRing A]

/-- The point of a homomorphism to a valuation domain is at most one on every element. -/
theorem vle_one_comap_ofValuationRing {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    (ψ : A →+* V) (a : A) : (comap ψ (ofValuationRing V)).toValuativeRel.vle a 1 := by
  rw [comap_vle, vle_ofValuationRing, map_one]
  exact one_dvd _

/-- A point of the valuation spectrum that is at most one on every element is the point of
a homomorphism to a valuation domain: the valuation subring of the fraction field of the
quotient by the support. -/
theorem exists_comap_ofValuationRing_eq (v : Spv A) (hv : ∀ a, v.toValuativeRel.vle a 1) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (ψ : A →+* V),
      comap ψ (ofValuationRing V) = v := by
  let K := FractionRing (A ⧸ v.supp)
  let q : Spv (A ⧸ v.supp) := quotientLift v.supp le_rfl
  have hq : comap (Ideal.Quotient.mk v.supp) q = v := comap_quotientLift v.supp le_rfl
  have hS : nonZeroDivisors (A ⧸ v.supp) ≤ q.supp.primeCompl := by
    intro x hx hmem
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ v.supp := by
      rw [← hq, mem_supp_iff, comap_vle, map_zero]
      exact (mem_supp_iff _ _).mp hmem
    exact nonZeroDivisors.ne_zero hx (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  let w : Spv K := localizationComapSection (nonZeroDivisors (A ⧸ v.supp)) K q hS
  let ψ₀ : A →+* K := (algebraMap (A ⧸ v.supp) K).comp (Ideal.Quotient.mk v.supp)
  have hw : comap ψ₀ w = v := by
    rw [← comap_comap, comap_localizationComapSection, hq]
  have hmem (a : A) : ψ₀ a ∈ w.valuation.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, ← map_one w.valuation, valuation_le_iff,
      ← map_one ψ₀, ← comap_vle, hw]
    exact hv a
  refine ⟨w.valuation.valuationSubring, inferInstance, inferInstance, inferInstance,
    ψ₀.codRestrict w.valuation.valuationSubring.toSubring hmem, ?_⟩
  rw [← comap_subtype_valuationSubring, comap_comap]
  exact hw

end TestMap

end TauCeti.ValuationSpectrum
