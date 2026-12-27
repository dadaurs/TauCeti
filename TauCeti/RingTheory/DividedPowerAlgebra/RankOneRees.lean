/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne

/-!
# Homogenizing rank-one divided powers

In the Rees algebra of the increasing degree filtration on Γ, the variable X
implements the filtration transitions. The copy of Γ inside the Rees algebra
sends each γₖ to γₖ Xᵏ. Together they give an injective map Γ[X] → Γ[X]
over arbitrary coefficients, including in positive characteristic.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Polynomial

variable {R : Type*} [CommRing R]

local notation "D" => DividedPowerAlgebra R R
local notation "b" => basisDpAtOne R
local notation "γ" k => dp R k (1 : R)

/-- Put a rank-one divided power into its own homogeneous degree. -/
def reesCoefficient (R : Type*) [CommRing R] :
    DividedPowerAlgebra R R →ₐ[R] Polynomial (DividedPowerAlgebra R R) :=
  liftRankOne (fun n ↦ monomial n (dp R n (1 : R))) (by simp [dp_zero]) (by
    intro m n
    rw [monomial_mul_monomial, dp_mul, map_nsmul])

theorem reesCoefficient_dp (k : ℕ) : reesCoefficient R (γ k) = monomial k (γ k) :=
  liftRankOne_dp_at_one _ _ _ _

/-- Each coefficient retains exactly one divided power coordinate. -/
theorem coeff_reesCoefficient (a : D) (k : ℕ) :
    (reesCoefficient R a).coeff k = (b).repr a k • γ k := by
  have ha : a ∈ Submodule.span R (Set.range (fun i ↦ γ i)) := by
    rw [span_range_dp_at_one]
    trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    change (reesCoefficient R (γ i)).coeff k = (b).repr (γ i) k • γ k
    rw [reesCoefficient_dp, coeff_monomial, Finsupp.single_apply,
      ← basisDpAtOne_apply, Module.Basis.repr_self_apply]
    by_cases h : i = k
    · subst i
      simp [basisDpAtOne_apply]
    · simp [h, Ne.symm h]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, coeff_add, hx, hy, map_add, add_apply, add_smul]
  | smul r x _ hx =>
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, hx, map_smul, smul_apply, smul_assoc]

/-- Homogenization fixing the transition variable X. -/
def reesHom (R : Type*) [CommRing R] :
    Polynomial (DividedPowerAlgebra R R) →+* Polynomial (DividedPowerAlgebra R R) :=
  Polynomial.eval₂RingHom (reesCoefficient R).toRingHom (X : Polynomial (DividedPowerAlgebra R R))

theorem reesHom_monomial (n : ℕ) (a : D) :
    reesHom R (monomial n a) = reesCoefficient R a * X ^ n :=
  eval₂_monomial _ _

theorem reesHom_monomial_dp (n k : ℕ) :
    reesHom R (monomial n (γ k)) = monomial (k + n) (γ k) := by
  rw [reesHom_monomial, reesCoefficient_dp, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem reesHom_X (R : Type*) [CommRing R] :
    reesHom R X = X :=
  eval₂_X _ _

/-- Read a source coordinate directly off the shifted polynomial. -/
theorem repr_coeff_reesHom_add (P : Polynomial D) (n k : ℕ) :
    (b).repr ((reesHom R P).coeff (k + n)) k = (b).repr (P.coeff n) k := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add (reesHom R), coeff_add, coeff_add, map_add (b).repr, map_add (b).repr,
      add_apply, add_apply, hP, hQ]
  | monomial m a =>
    rw [reesHom_monomial, coeff_mul_X_pow', coeff_monomial, Finsupp.single_apply]
    by_cases h : m = n
    · subst m
      simp [coeff_reesCoefficient, ← basisDpAtOne_apply]
    · rw [ite_eq_right (Ne.symm h), map_zero, zero_apply]
      split
      · rw [coeff_reesCoefficient, map_smul, smul_apply, ← basisDpAtOne_apply,
          Module.Basis.repr_self_apply, ite_eq_right (by omega), smul_zero]
      · simp

theorem reesHom_injective (R : Type*) [CommRing R] :
    Function.Injective (reesHom R) := by
  intro P Q h
  ext n
  apply (basisDpAtOne R).ext_elem
  intro k
  rw [← repr_coeff_reesHom_add, ← repr_coeff_reesHom_add Q, h]

end DividedPowerAlgebra
