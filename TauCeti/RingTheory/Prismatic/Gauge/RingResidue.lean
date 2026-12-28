/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Ring

/-!
# The common origin of the two gauge divisors

Killing both coordinates gives exactly the coefficient ring modulo p.
This computes the closed stratum before taking the multiplicative group
quotient of the gauge chart.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open Ideal

variable (W : Type*) [CommRing W] (p : ℕ)

/-- Base of the special fibre. -/
abbrev residue := W ⧸ span {(p : W)}

theorem p_eq_zero_residue : (p : residue W p) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact mem_span_singleton_self _

/-- Every algebra in which p vanishes receives a canonical map from the special base. -/
def fromResidue {A : Type*} [CommRing A] [Algebra W A] (hp : (p : A) = 0) :
    residue W p →ₐ[W] A :=
  Ideal.Quotient.liftₐ _ (Algebra.ofId W A) (by
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_natCast, hp, zero_mul])

theorem fromResidue_mk {A : Type*} [CommRing A] [Algebra W A] (hp : (p : A) = 0)
    (a : W) : fromResidue W p hp (Ideal.Quotient.mk _ a) = algebraMap W A a := by rfl

/-- The section on the special fibre with both coordinates zero. -/
def origin : ReesRing W p →ₐ[W] residue W p :=
  lift p 0 0 (by rw [zero_mul, p_eq_zero_residue])

@[simp]
theorem origin_t : origin W p (t W p) = 0 := lift_t _ _ _ _

@[simp]
theorem origin_u : origin W p (u W p) = 0 := lift_u _ _ _ _

theorem p_mem_span_t : (p : ReesRing W p) ∈ span {t W p} := by
  rw [← t_mul_u W p, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

theorem p_mem_span_u : (p : ReesRing W p) ∈ span {u W p} := by
  rw [← u_mul_t W p, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

theorem ker_origin : RingHom.ker (origin W p).toRingHom = span {t W p, u W p} := by
  let I := span {t W p, u W p}
  let π := Ideal.Quotient.mkₐ W I
  have ht : π (t W p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
  have hu : π (u W p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
  have hp : (p : ReesRing W p ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, ← t_mul_u W p]
    exact Ideal.mul_mem_right _ _ (subset_span (by simp))
  have he : π = (fromResidue (A := ReesRing W p ⧸ I) W p hp).comp (origin W p) :=
    hom_ext (by simp [ht]) (by simp [hu])
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
  · change origin W p z = 0 at hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π z = 0
    rw [he, AlgHom.comp_apply, hz, map_zero]
  · intro z hz
    change origin W p z = 0
    rcases hz with rfl | hz
    · exact origin_t _ _
    · rw [Set.mem_singleton_iff.mp hz, origin_u]

theorem origin_surjective : Function.Surjective (origin W p) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap W _ a, (origin W p).commutes a⟩

/-- The scheme-theoretic intersection of the two coordinate divisors. -/
def originEquiv : (ReesRing W p ⧸ span {t W p, u W p}) ≃ₐ[W] residue W p :=
  (Ideal.quotientEquivAlgOfEq W (ker_origin W p).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (origin_surjective W p))

@[simp]
theorem originEquiv_mk (x : ReesRing W p) :
    originEquiv W p (Ideal.Quotient.mk _ x) = origin W p x := by rfl

end TauCeti.Prismatic.Gauge
