/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingTransverse
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# The nodal special fibre as two affine lines glued at zero

The two restrictions identify the chart modulo p with the algebra
of pairs of polynomials with equal constant coefficient. This describes
the affine scheme before the grading quotient.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open Ideal Polynomial

variable (W : Type*) [CommRing W] (p : ℕ)

private def axisOrigin : Polynomial (residue W p) →ₐ[W] residue W p where
  toRingHom := constantCoeff
  commutes' a := by rw [Polynomial.algebraMap_apply]; simp

theorem constantCoeff_tZero (z : ReesRing W p) :
    constantCoeff (tZero W p z) = origin W p z := by
  have h : (axisOrigin W p).comp (tZero W p) = origin W p := by
    apply hom_ext
    · rw [AlgHom.comp_apply, tZero_t, map_zero, origin_t]
    · rw [AlgHom.comp_apply, tZero_u, origin_u]
      change constantCoeff (X : Polynomial (residue W p)) = 0
      simp
  exact DFunLike.congr_fun h z

theorem constantCoeff_uZero (z : ReesRing W p) :
    constantCoeff (uZero W p z) = origin W p z := by
  have h : (axisOrigin W p).comp (uZero W p) = origin W p := by
    apply hom_ext
    · rw [AlgHom.comp_apply, uZero_t, origin_t]
      change constantCoeff (X : Polynomial (residue W p)) = 0
      simp
    · rw [AlgHom.comp_apply, uZero_u, map_zero, origin_u]
  exact DFunLike.congr_fun h z

/-- Two functions on the axes extend exactly when their constants coincide. -/
theorem mem_range_axes (f g : Polynomial (residue W p)) :
    (f, g) ∈ (axes W p).range ↔ constantCoeff f = constantCoeff g := by
  constructor
  · rintro ⟨z, hz⟩
    change axes W p z = (f, g) at hz
    rw [axes_apply] at hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    rw [constantCoeff_tZero, constantCoeff_uZero]
  · intro he
    obtain ⟨x, hx⟩ := (tZeroEquiv W p).surjective f
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := (uZeroEquiv W p).surjective g
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [tZeroEquiv_mk] at hx
    rw [uZeroEquiv_mk] at hy
    rw [← hx, ← hy, constantCoeff_tZero, constantCoeff_uZero] at he
    have hz : a - b ∈ RingHom.ker (origin W p).toRingHom := by
      change origin W p (a - b) = 0
      rw [map_sub, he, sub_self]
    rw [ker_origin, mem_span_pair] at hz
    obtain ⟨c, d, hcd⟩ := hz
    have h : a - c * t W p = b + d * u W p := by
      rw [sub_eq_iff_eq_add, add_assoc, add_comm (d * _), hcd, add_sub_cancel]
    refine ⟨a - c * t W p, ?_⟩
    change axes W p _ = (f, g)
    rw [axes_apply]
    exact Prod.ext (by simpa using hx) (by rw [h]; simpa using hy)

/-- The algebra of the special fibre, with image described by `mem_range_axes`. -/
def specialFibreEquiv :
    (ReesRing W p ⧸ span {(p : ReesRing W p)}) ≃ₐ[W] (axes W p).range :=
  (Ideal.quotientEquivAlgOfEq W (ker_axes W p).symm).trans
    (Ideal.quotientKerEquivRange (axes W p))

theorem specialFibreEquiv_mk (z : ReesRing W p) :
    (specialFibreEquiv W p (Ideal.Quotient.mk _ z)).val = (tZero W p z, uZero W p z) :=
  by exact axes_apply W p z

end TauCeti.Prismatic.Gauge
