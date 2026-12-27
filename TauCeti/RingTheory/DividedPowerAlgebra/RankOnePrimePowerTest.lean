/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOnePrimePower
public import TauCeti.RingTheory.DividedPowerAlgebra.Augmentation
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Separating prime-power divided powers from finite sets

If p is a nonunit in R, reduction modulo p supplies a nonzero square-zero
test element. For any finite set of divided power polynomials, the tests
in sufficiently high prime-power degrees agree with augmentation on that set.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Filter TrivSqZeroExt Ideal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ}
  (hp : p.Prime) {z : A} (hz : z * z = 0) (hpz : p • z = 0)

local notation "D" => DividedPowerAlgebra R R

/-- The test maps agree pointwise with augmentation in all sufficiently high degrees. -/
theorem eventually_primePowerLift (x : D) :
    ∀ᶠ k in atTop, primePowerLift hp k hz hpz R x =
      algebraMap R A (augmentation R R x) := by
  have hx : x ∈ Submodule.span R (Set.range (fun n ↦ dp R n (1 : R))) := by
    rw [span_range_dp_at_one]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rcases eq_or_ne n 0 with rfl | hn
    · simp [dp_zero]
    filter_upwards [eventually_ge_atTop n] with k hk
    have hl : n < p ^ k := lt_of_le_of_lt hk
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le k))
    rw [primePowerLift_dp hp k hz hpz R hn, ite_eq_right hl.ne,
      augmentation_dp_of_ne_zero hn, map_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with k hk hl
    rw [map_add, hk, hl, map_add, map_add]
  | smul r x _ hx =>
    filter_upwards [hx] with k hk
    rw [map_smul, hk, map_smul, smul_eq_mul, map_mul, Algebra.smul_def]

/-- The coefficient ring modulo p provides a test for every noninvertible prime. -/
theorem exists_squareZero_of_not_isUnit (h : ¬IsUnit (p : R)) :
    ∃ z : TrivSqZeroExt (R ⧸ span {(p : R)}) (R ⧸ span {(p : R)}),
      z ≠ 0 ∧ z * z = 0 ∧ p • z = 0 := by
  let K := R ⧸ span {(p : R)}
  have : Nontrivial K := Ideal.Quotient.nontrivial_iff.mpr
    (fun he ↦ h (span_singleton_eq_top.mp he))
  have he : (p : K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (span {(p : R)})), Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  refine ⟨inr (1 : K), fun h₁ ↦ one_ne_zero (inr_injective
    (h₁.trans (inr_zero (R := K)).symm)), inr_mul_inr _ _ _, ?_⟩
  rw [nsmul_eq_mul, ← inl_natCast, he, inl_zero, zero_mul]

end DividedPowerAlgebra
