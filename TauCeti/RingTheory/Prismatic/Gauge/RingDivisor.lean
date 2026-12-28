/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingResidue
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The two coordinate divisors of the gauge chart

Each axis is an affine line over the coefficient ring modulo p.
The surviving coordinate is the polynomial indeterminate.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open Ideal Polynomial

variable (W : Type*) [CommRing W] (p : ℕ)

private theorem p_eq_zero_axis : (p : Polynomial (residue W p)) = 0 := by
  rw [← map_natCast C, p_eq_zero_residue, map_zero]

/-- Restriction to the axis t = 0. -/
def tZero : ReesRing W p →ₐ[W] Polynomial (residue W p) :=
  lift p 0 X (by rw [zero_mul, p_eq_zero_axis])

/-- Restriction to the axis u = 0. -/
def uZero : ReesRing W p →ₐ[W] Polynomial (residue W p) :=
  lift p X 0 (by rw [mul_zero, p_eq_zero_axis])

@[simp]
theorem tZero_t : tZero W p (t W p) = 0 := lift_t _ _ _ _

@[simp]
theorem tZero_u : tZero W p (u W p) = X := lift_u _ _ _ _

@[simp]
theorem uZero_u : uZero W p (u W p) = 0 := lift_u _ _ _ _

@[simp]
theorem uZero_t : uZero W p (t W p) = X := lift_t _ _ _ _

private theorem axis_surjective (f : ReesRing W p →ₐ[W] Polynomial (residue W p))
    (y : ReesRing W p) (hy : f y = X) : Function.Surjective f := by
  intro g
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hb
    exact ⟨x + z, map_add f x z⟩
  | monomial n a =>
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨algebraMap W _ c * y ^ n, ?_⟩
    rw [map_mul, map_pow, hy, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.C_mul_X_pow_eq_monomial]
    rfl

private theorem ker_axis (f : ReesRing W p →ₐ[W] Polynomial (residue W p))
    (x y : ReesRing W p) (hx : f x = 0) (hy : f y = X)
    (hxy : x = t W p ∧ y = u W p ∨ x = u W p ∧ y = t W p) :
    RingHom.ker f.toRingHom = span {x} := by
  let I := span {x}
  let π := Ideal.Quotient.mkₐ W I
  have hz : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
  have hp : (p : ReesRing W p ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact p_mem_span_t W p
    · exact p_mem_span_u W p
  let g := Polynomial.aevalTower (fromResidue (A := ReesRing W p ⧸ I) W p hp) (π y)
  have h₁ : π x = (g.comp f) x := by rw [AlgHom.comp_apply, hx, map_zero, hz]
  have h₂ : π y = (g.comp f) y := by
    rw [AlgHom.comp_apply, hy]
    exact (Polynomial.aevalTower_X _ _).symm
  have he : π = g.comp f := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hom_ext h₁ h₂
    · exact hom_ext h₂ h₁
  refine le_antisymm (fun z hz ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  change f z = 0 at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π z = 0
  rw [he, AlgHom.comp_apply, hz, map_zero]

theorem ker_tZero : RingHom.ker (tZero W p).toRingHom = span {t W p} :=
  ker_axis W p _ _ _ (tZero_t W p) (tZero_u W p) (Or.inl ⟨rfl, rfl⟩)

theorem ker_uZero : RingHom.ker (uZero W p).toRingHom = span {u W p} :=
  ker_axis W p _ _ _ (uZero_u W p) (uZero_t W p) (Or.inr ⟨rfl, rfl⟩)

/-- The t-divisor is the affine line with coordinate u. -/
def tZeroEquiv : (ReesRing W p ⧸ span {t W p}) ≃ₐ[W] Polynomial (residue W p) :=
  (Ideal.quotientEquivAlgOfEq W (ker_tZero W p).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (axis_surjective W p _ _ (tZero_u W p)))

/-- The u-divisor is the affine line with coordinate t. -/
def uZeroEquiv : (ReesRing W p ⧸ span {u W p}) ≃ₐ[W] Polynomial (residue W p) :=
  (Ideal.quotientEquivAlgOfEq W (ker_uZero W p).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (axis_surjective W p _ _ (uZero_t W p)))

@[simp]
theorem tZeroEquiv_mk (z : ReesRing W p) :
    tZeroEquiv W p (Ideal.Quotient.mk _ z) = tZero W p z := by rfl

@[simp]
theorem uZeroEquiv_mk (z : ReesRing W p) :
    uZeroEquiv W p (Ideal.Quotient.mk _ z) = uZero W p z := by rfl

end TauCeti.Prismatic.Gauge
