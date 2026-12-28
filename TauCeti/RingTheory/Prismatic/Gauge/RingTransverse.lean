/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingDivisor
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Transversality of the two coordinates

Each coordinate acts regularly on the opposite axis over any base.
Consequently the union of the two axes is exactly the special fibre.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open Ideal Polynomial

variable (W : Type*) [CommRing W] (p : ℕ)

private theorem regular_of_map_X {A B : Type*} [CommRing A] [CommRing B]
    [Algebra W A] [Algebra W B] (e : A ≃ₐ[W] Polynomial B)
    {z : A} (hz : e z = X) : IsRegular z := by
  apply (Commute.isRegular_iff (fun _ ↦ mul_comm _ _)).mpr
  intro x y he
  apply e.injective
  apply Polynomial.isRegular_X.left
  have h := congrArg e he
  dsimp only at h
  rw [map_mul, map_mul, hz] at h
  exact h

/-- The second coordinate cuts out the origin regularly on the first axis. -/
theorem regular_u_mod_t :
    IsRegular (Ideal.Quotient.mk (span {t W p}) (u W p)) :=
  regular_of_map_X W (A := ReesRing W p ⧸ span {t W p}) (B := residue W p)
    (tZeroEquiv W p) (z := Ideal.Quotient.mk _ (u W p))
    ((tZeroEquiv_mk W p _).trans (tZero_u W p))

/-- The first coordinate cuts out the origin regularly on the second axis. -/
theorem regular_t_mod_u :
    IsRegular (Ideal.Quotient.mk (span {u W p}) (t W p)) :=
  regular_of_map_X W (A := ReesRing W p ⧸ span {u W p}) (B := residue W p)
    (uZeroEquiv W p) (z := Ideal.Quotient.mk _ (t W p))
    ((uZeroEquiv_mk W p _).trans (uZero_t W p))

/-- The scheme-theoretic union of the axes is cut out by p. -/
theorem span_t_inf_span_u :
    span {t W p} ⊓ span {u W p} = span {(p : ReesRing W p)} := by
  refine le_antisymm (fun z hz ↦ ?_)
    ((span_singleton_le_iff_mem _).mpr ⟨p_mem_span_t W p, p_mem_span_u W p⟩)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hz.2
  have he : z ∈ RingHom.ker (tZero W p).toRingHom := by rw [ker_tZero]; exact hz.1
  change tZero W p z = 0 at he
  rw [hx, map_mul, tZero_u, Polynomial.isRegular_X.left.mul_left_eq_zero_iff] at he
  have hm : x ∈ RingHom.ker (tZero W p).toRingHom := he
  rw [ker_tZero, Ideal.mem_span_singleton] at hm
  obtain ⟨y, hy⟩ := hm
  rw [Ideal.mem_span_singleton, hx, hy, ← mul_assoc, u_mul_t]
  exact dvd_mul_right _ _

/-- Restriction to the two polynomial axes together. -/
def axes : ReesRing W p →ₐ[W] Polynomial (residue W p) × Polynomial (residue W p) :=
  (tZero W p).prod (uZero W p)

theorem axes_apply (z : ReesRing W p) : axes W p z = (tZero W p z, uZero W p z) := by rfl

theorem ker_axes : RingHom.ker (axes W p).toRingHom = span {(p : ReesRing W p)} := by
  rw [← span_t_inf_span_u, ← ker_tZero, ← ker_uZero]
  ext z
  change (tZero W p z, uZero W p z) = (0, 0) ↔ tZero W p z = 0 ∧ uZero W p z = 0
  exact Prod.mk.injEq .. |>.to_iff

end TauCeti.Prismatic.Gauge
