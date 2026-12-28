/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingLocalization

/-!
# Cartier equations on the chart

Each coordinate is regular if and only if the base is p-torsion-free.
Thus the two zero loci are effective Cartier divisors over that base.
-/

public section

namespace TauCeti.Prismatic.Gauge

variable (W : Type*) [CommRing W] (p : ℕ)

/-- The regularity of p ascends to the chart. -/
theorem regular_p (hp : IsLeftRegular (p : W)) : IsRegular (p : ReesRing W p) := by
  apply (Commute.isRegular_iff (fun _ ↦ mul_comm _ _)).mpr
  intro x y h
  change (p : ReesRing W p) * x = (p : ReesRing W p) * y at h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul] at h
  apply (normalForm W p).injective
  apply Finsupp.ext
  intro i
  apply hp
  have he := congrArg (normalForm W p) h
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul W, ← Nat.cast_smul_eq_nsmul W] at he
  exact DFunLike.congr_fun he i

/-- Regularity criterion for the t-coordinate. -/
theorem regular_t_iff : IsRegular (t W p) ↔ IsLeftRegular (p : W) := by
  constructor
  · intro ht x y h
    apply smul_monomial_injective W p (-1)
    apply ht.left
    change (p : W) * x = (p : W) * y at h
    dsimp only
    rw [monomial_neg_one, mul_smul_comm, mul_smul_comm, t_mul_u]
    have he := congrArg (algebraMap W (ReesRing W p)) h
    rw [map_mul, map_mul, map_natCast, mul_comm, mul_comm _ (algebraMap _ _ y)] at he
    exact (Algebra.smul_def x _).trans (he.trans (Algebra.smul_def y _).symm)
  · intro hp
    exact IsRegular.of_mul_left (b := u W p) (by rw [t_mul_u]; exact regular_p W p hp)

/-- Regularity criterion for the u-coordinate. -/
theorem regular_u_iff : IsRegular (u W p) ↔ IsLeftRegular (p : W) := by
  constructor
  · intro hu
    apply (regular_t_iff W p).mp
    apply (Commute.isRegular_iff (fun _ ↦ mul_comm _ _)).mpr
    intro a b h
    apply (swap W p).injective
    apply hu.left
    have he := congrArg (swap W p) h
    dsimp only at he
    rw [map_mul, map_mul, swap_t] at he
    exact he
  · intro hp
    exact IsRegular.of_mul_right (a := t W p) (by rw [t_mul_u]; exact regular_p W p hp)

end TauCeti.Prismatic.Gauge
