/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne
import Mathlib.Data.Nat.Multiplicity

/-!
# Square-zero tests for prime-power divided powers

For a prime p and a square-zero element z killed by p, one may assign z
to any chosen γ_(p^k) and kill the other positive divided powers.
No reduction of the coefficient ring is needed.
-/

public noncomputable section

namespace DividedPowerAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {p : ℕ} (hp : p.Prime) (k : ℕ) {z : A} (hz : z * z = 0) (hpz : p • z = 0)

/-- The sequence supported in degrees zero and p^k. -/
def primePowerSequence (p k : ℕ) (z : A) (n : ℕ) : A :=
  if n = 0 then 1 else if n = p ^ k then z else 0

include hp hz hpz in
theorem primePowerSequence_mul (m n : ℕ) :
    primePowerSequence p k z m * primePowerSequence p k z n =
      (m + n).choose m • primePowerSequence p k z (m + n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [primePowerSequence]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primePowerSequence]
  have hm' : m + n ≠ 0 := by omega
  have h : primePowerSequence p k z m * primePowerSequence p k z n = 0 := by
    simp only [primePowerSequence, ite_eq_right hm, ite_eq_right hn]
    split_ifs <;> simp [hz]
  rw [h, primePowerSequence, ite_eq_right hm']
  split
  · rename_i he
    rw [he]
    obtain ⟨r, hmul⟩ := hp.dvd_choose_pow (n := k) hm (by omega)
    rw [hmul, mul_comm p r, mul_smul, hpz, smul_zero]
  · rw [smul_zero]

/-- A lift supported in a single positive prime-power degree. -/
def primePowerLift (R : Type*) [CommRing R] [Algebra R A] :
    DividedPowerAlgebra R R →ₐ[R] A :=
  liftRankOne (primePowerSequence p k z) (by simp [primePowerSequence])
    (primePowerSequence_mul hp k hz hpz)

theorem primePowerLift_dp (R : Type*) [CommRing R] [Algebra R A] {n : ℕ} (hn : n ≠ 0) :
    primePowerLift hp k hz hpz R (dp R n (1 : R)) = if n = p ^ k then z else 0 := by
  rw [primePowerLift, liftRankOne_dp_at_one, primePowerSequence, ite_eq_right hn]

theorem primePowerLift_dp_self (R : Type*) [CommRing R] [Algebra R A] :
    primePowerLift hp k hz hpz R (dp R (p ^ k) (1 : R)) = z := by
  rw [primePowerLift_dp hp k hz hpz R (pow_ne_zero _ hp.ne_zero), ite_eq_left rfl]

end DividedPowerAlgebra
