/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Ring

/-!
# The two sections of the gauge chart

Specializing one coordinate to one forces the other to be p.
The two schemes cut out by these equations are copies of the base.
The Frobenius twist used for gluing is separate from these ordinary
algebra maps.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open Ideal

universe v

variable (W : Type v) [CommRing W] (p : ℕ)

/-- The untwisted de Rham section, given by `t = 1`. -/
def atT : ReesRing W p →ₐ[W] W :=
  lift p 1 p (one_mul _)

/-- The Hodge–Tate section, given by `u = 1`. -/
def atU : ReesRing W p →ₐ[W] W :=
  lift p p 1 (mul_one _)

@[simp]
theorem atT_t : atT W p (t W p) = 1 := lift_t _ _ _ _

@[simp]
theorem atT_u : atT W p (u W p) = p := lift_u _ _ _ _

@[simp]
theorem atU_t : atU W p (t W p) = p := lift_t _ _ _ _

@[simp]
theorem atU_u : atU W p (u W p) = 1 := lift_u _ _ _ _

private theorem ker_section (f : ReesRing W p →ₐ[W] W) (a : ReesRing W p)
    (ha : f a = 1)
    (h : ∀ (A : Type v) [CommRing A] [Algebra W A] (g : ReesRing W p →ₐ[W] A),
      g a = 1 → g = (Algebra.ofId W A).comp f) :
    RingHom.ker f.toRingHom = span {a - 1} := by
  refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
  · let I := span {a - 1}
    let π := Ideal.Quotient.mkₐ W I
    have he : π a = 1 := by
      rw [← sub_eq_zero, ← map_one π, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
    change f x = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [h (ReesRing W p ⧸ I) π he, AlgHom.comp_apply, hx, map_zero]
  · change f (a - 1) = 0
    rw [map_sub, ha, map_one, sub_self]

theorem ker_atT : RingHom.ker (atT W p).toRingHom = span {t W p - 1} := by
  apply ker_section W p _ _ (atT_t W p)
  intro A _ _ g hg
  apply hom_ext
  · simp [hg]
  · have h := congrArg g (t_mul_u W p)
    rw [map_mul, hg, one_mul, map_natCast] at h
    simpa using h

theorem ker_atU : RingHom.ker (atU W p).toRingHom = span {u W p - 1} := by
  apply ker_section W p _ _ (atU_u W p)
  intro A _ _ g hg
  apply hom_ext
  · have h := congrArg g (u_mul_t W p)
    rw [map_mul, hg, one_mul, map_natCast] at h
    simpa using h
  · simp [hg]

/-- The quotient by `t - 1` recovers the coefficient algebra. -/
def quotientAtT : (ReesRing W p ⧸ span {t W p - 1}) ≃ₐ[W] W :=
  (Ideal.quotientEquivAlgOfEq W (ker_atT W p).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := atT W p)
      (fun x ↦ ⟨algebraMap W _ x, (atT W p).commutes x⟩))

/-- The quotient by `u - 1` recovers the coefficient algebra. -/
def quotientAtU : (ReesRing W p ⧸ span {u W p - 1}) ≃ₐ[W] W :=
  (Ideal.quotientEquivAlgOfEq W (ker_atU W p).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := atU W p)
      (fun x ↦ ⟨algebraMap W _ x, (atU W p).commutes x⟩))

@[simp]
theorem quotientAtT_mk (x : ReesRing W p) :
    quotientAtT W p (Ideal.Quotient.mk _ x) = atT W p x := by rfl

@[simp]
theorem quotientAtU_mk (x : ReesRing W p) :
    quotientAtU W p (Ideal.Quotient.mk _ x) = atU W p x := by rfl

end TauCeti.Prismatic.Gauge
