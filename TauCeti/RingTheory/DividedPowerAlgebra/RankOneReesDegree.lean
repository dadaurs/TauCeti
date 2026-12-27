/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOneReesRange

/-!
# Minimal symbol degrees of independent divided powers

An independent divided power sequence admits no accidental degree drops
in its Rees presentation. In particular the first divided power does not
lift to a constant polynomial.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (F : DividedPowerAlgebra R R →ₐ[R] A)

local notation "D" => DividedPowerAlgebra R R
local notation "γ" k => dp R k (1 : R)

theorem reesLift_algebraMap (r : R) :
    reesLift F (algebraMap R (Polynomial D) r) = C (algebraMap R A r) := by
  rw [reesLift_apply, Polynomial.algebraMap_apply, reesHom_C, AlgHom.commutes,
    Polynomial.algebraMap_apply, map_C]
  exact congrArg C (F.commutes r)

theorem reesLift_C_dp (k : ℕ) :
    reesLift F (C (γ k)) = monomial k (F (γ k)) := by
  simpa only [monomial_zero_left, add_zero] using reesLift_monomial_dp F 0 k

variable [Nontrivial R] (hi : Function.Injective F)

include hi in
/-- A basis vector of intrinsic degree k appears exactly in degrees at least k. -/
theorem monomial_dp_mem_range_reesLift_iff (n k : ℕ) :
    monomial n (F (γ k)) ∈ Set.range (reesLift F) ↔ k ≤ n := by
  constructor
  · intro h
    have hn := (mem_range_reesLift_iff F _).mp h n
    rw [coeff_monomial, Finsupp.single_eq_same] at hn
    obtain ⟨x, hx, he⟩ := hn
    have hx' := hi (show F x = F (γ k) from he)
    subst x
    have hb : (basisDpAtOne R) k ∈
        Submodule.span R (basisDpAtOne R '' Set.Iic n) := by
      simpa only [SetLike.mem_coe, basisDpAtOne_apply, show ⇑(basisDpAtOne R) = fun i ↦ γ i from
        funext (basisDpAtOne_apply R)] using hx
    rw [Module.Basis.mem_span_image, Module.Basis.repr_self] at hb
    exact hb (show k ∈ (Finsupp.single k (1 : R)).support by simp)
  · intro h
    exact ⟨monomial (n - k) (γ k), by rw [reesLift_monomial_dp, Nat.add_sub_of_le h]⟩

include hi in
theorem not_surjective_reesLift : ¬Function.Surjective (reesLift F) := by
  intro h
  exact Nat.not_succ_le_zero 0 ((monomial_dp_mem_range_reesLift_iff F hi 0 1).mp (h _))

end DividedPowerAlgebra
