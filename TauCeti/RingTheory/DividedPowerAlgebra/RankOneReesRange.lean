/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOneRees
public import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# The range of the rank-one Rees map

Given a divided power sequence in an R-algebra A, the induced map Γ[X] → A[X]
has image the polynomials whose n-th coefficient is in the span of the first
n+1 elements of the sequence. Independence of the sequence is only needed
for injectivity.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

local notation "D" => DividedPowerAlgebra R R
local notation "γ" k => dp R k (1 : R)
local notation "L" n => Submodule.span R ((fun k ↦ γ k) '' Set.Iic n)

theorem reesHom_C (a : D) : reesHom R (C a) = reesCoefficient R a := by
  rw [← monomial_zero_left, reesHom_monomial, pow_zero, mul_one]

theorem reesHom_smul (r : R) (P : Polynomial D) :
    reesHom R (r • P) = r • reesHom R P := by
  rw [Algebra.smul_def, map_mul, Polynomial.algebraMap_apply, reesHom_C, AlgHom.commutes,
    ← Algebra.smul_def]

/-- The degree bound on every coefficient of a homogenized polynomial. -/
theorem coeff_reesHom_mem_span (P : Polynomial D) (n : ℕ) :
    (reesHom R P).coeff n ∈ L n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add, coeff_add]; exact add_mem hp hq
  | monomial m a =>
    rw [reesHom_monomial, coeff_mul_X_pow']
    split
    · rw [coeff_reesCoefficient]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n - m, Nat.sub_le n m, rfl⟩)
    · exact zero_mem _

theorem monomial_mem_range_reesHom {n : ℕ} {a : D} (ha : a ∈ L n) :
    monomial n a ∈ Set.range (reesHom R) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨monomial (n - k) (γ k), ?_⟩
    rw [reesHom_monomial_dp, Nat.add_sub_of_le hk]
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, by rw [map_add, map_add, hP, hQ]⟩
  | smul r x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨r • P, by rw [reesHom_smul, hP, smul_monomial]⟩

variable (F : DividedPowerAlgebra R R →ₐ[R] A)

/-- The Rees map attached to a rank-one divided power sequence. -/
def reesLift : Polynomial D →+* Polynomial A :=
  (Polynomial.mapRingHom F.toRingHom).comp (reesHom R)

theorem reesLift_apply (P : Polynomial D) :
    reesLift F P = (reesHom R P).map F.toRingHom := by
  rw [reesLift, RingHom.comp_apply, coe_mapRingHom]

theorem reesLift_monomial_dp (n k : ℕ) :
    reesLift F (monomial n (γ k)) = monomial (k + n) (F (γ k)) := by
  rw [reesLift, RingHom.comp_apply, reesHom_monomial_dp, coe_mapRingHom, map_monomial]
  rfl

theorem reesLift_X : reesLift F X = X := by
  rw [reesLift, RingHom.comp_apply, reesHom_X, coe_mapRingHom, map_X]

theorem reesLift_injective (hi : Function.Injective F) : Function.Injective (reesLift F) :=
  (Polynomial.map_injective F.toRingHom hi).comp (reesHom_injective R)

/-- This description also works for divided powers with relations. -/
theorem mem_range_reesLift_iff (P : Polynomial A) :
    P ∈ Set.range (reesLift F) ↔ ∀ n, P.coeff n ∈ Submodule.map F.toLinearMap (L n) := by
  constructor
  · rintro ⟨Q, rfl⟩ n
    refine ⟨_, coeff_reesHom_mem_span Q n, ?_⟩
    rw [reesLift, RingHom.comp_apply, coe_mapRingHom, coeff_map]
    rfl
  · intro h
    have hm (n : ℕ) : monomial n (P.coeff n) ∈ Set.range (reesLift F) := by
      obtain ⟨a, ha, he⟩ := h n
      obtain ⟨Q, hQ⟩ := monomial_mem_range_reesHom ha
      refine ⟨Q, ?_⟩
      rw [reesLift, RingHom.comp_apply, hQ, coe_mapRingHom, map_monomial]
      exact congrArg (monomial n) he
    choose Q hQ using hm
    exact ⟨∑ n ∈ P.support, Q n, by rw [map_sum]; simp_rw [hQ]; exact P.as_sum_support.symm⟩

end DividedPowerAlgebra
