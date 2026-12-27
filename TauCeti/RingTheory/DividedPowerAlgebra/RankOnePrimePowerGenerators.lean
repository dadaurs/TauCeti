/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOnePrimePowerTest
public import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Basic

/-!
# Minimal generators of a rank-one divided power algebra at p

For a nonzero coefficient ring with p in its Jacobson radical, a set of
divided powers generates as an ordinary algebra exactly when every p-power
degree occurs. The forward implication uses square-zero tests and only
requires p to be a nonunit.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Ideal

variable {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)

local notation "D" => DividedPowerAlgebra R R
local notation:max "γ" k:arg => dp R k (1 : R)

include hp in
/-- Each p-power generator is indispensable even if every other degree is allowed. -/
theorem dp_prime_pow_mem_adjoin_iff (hu : ¬IsUnit (p : R)) (s : Set ℕ) (k : ℕ) :
    γ (p ^ k) ∈ Algebra.adjoin R ((fun n ↦ γ n) '' s) ↔ p ^ k ∈ s := by
  refine ⟨fun h ↦ ?_, fun hk ↦ Algebra.subset_adjoin ⟨_, hk, rfl⟩⟩
  by_contra hk
  obtain ⟨z, hn, hz, hpz⟩ := exists_squareZero_of_not_isUnit hu
  let f := primePowerLift hp k hz hpz R
  let g := (Algebra.ofId R (TrivSqZeroExt (R ⧸ span {(p : R)})
    (R ⧸ span {(p : R)}))).comp (augmentation R R)
  have hl : Algebra.adjoin R ((fun n ↦ γ n) '' s) ≤ AlgHom.equalizer f g := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    change f (γ i) = g (γ i)
    rcases eq_or_ne i 0 with rfl | hi₀
    · simp [dp_zero]
    have hne : i ≠ p ^ k := fun he ↦ hk (he ▸ hi)
    unfold f g
    rw [primePowerLift_dp hp k hz hpz R hi₀, ite_eq_right hne, AlgHom.comp_apply,
      augmentation_dp_of_ne_zero hi₀, map_zero]
  have he : f (γ (p ^ k)) = g (γ (p ^ k)) := hl h
  unfold f g at he
  rw [primePowerLift_dp_self, AlgHom.comp_apply, augmentation_dp_of_ne_zero
    (pow_ne_zero _ hp.ne_zero), map_zero] at he
  exact hn he

include hp in
/-- Prime powers generate by induction using an invertible intermediate binomial coefficient. -/
theorem eq_top_of_dp_prime_pow_mem (hJ : (p : R) ∈ Ring.jacobson R)
    (B : Subalgebra R D) (hB : ∀ k : ℕ, γ (p ^ k) ∈ B) : B = ⊤ := by
  have h (n : ℕ) : γ n ∈ B := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · rw [dp_zero]
        exact one_mem _
      by_cases he : ∃ k : ℕ, n = p ^ k
      · obtain ⟨k, rfl⟩ := he
        exact hB k
      obtain ⟨i, h₁, h₂, h₃⟩ := hp.exists_not_dvd_choose hn (not_exists.mp he)
      obtain ⟨u, hu⟩ := TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson
        hJ (hp.coprime_iff_not_dvd.mpr h₃)
      have hm := B.mul_mem (ih i h₂) (ih (n - i) (by omega))
      rw [dp_mul, Nat.add_sub_of_le h₂.le, ← Nat.cast_smul_eq_nsmul R, ← hu] at hm
      simpa [smul_smul] using B.toSubmodule.smul_mem (↑u⁻¹ : R) hm
  refine top_unique fun x _ ↦ ?_
  have hx : x ∈ Submodule.span R (Set.range (fun n ↦ γ n)) := by
    rw [span_range_dp_at_one]
    trivial
  exact (Submodule.span_le.mpr (show Set.range (fun n ↦ γ n) ⊆ B.toSubmodule by
    rintro _ ⟨n, rfl⟩
    exact h n)) hx

include hp in
theorem adjoin_dp_eq_top_iff [Nontrivial R] (hJ : (p : R) ∈ Ring.jacobson R) (s : Set ℕ) :
    Algebra.adjoin R ((fun n ↦ γ n) '' s) = ⊤ ↔ ∀ k : ℕ, p ^ k ∈ s := by
  have hu : ¬IsUnit (p : R) := by
    intro h
    have he := (eq_top_iff_one _).mpr ((span_singleton_le_iff_mem _).mpr hJ
      (mem_span_singleton.mpr (isUnit_iff_dvd_one.mp h)))
    rw [← jacobson_bot, jacobson_eq_top_iff] at he
    exact bot_ne_top he
  simp_rw [← dp_prime_pow_mem_adjoin_iff hp hu s]
  exact ⟨fun h _ ↦ h.symm ▸ Algebra.mem_top, eq_top_of_dp_prime_pow_mem hp hJ _⟩

end DividedPowerAlgebra
