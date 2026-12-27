/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne

import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Leading coefficients of rank-one divided powers

The highest coordinate on the span of the first n+1 divided powers is
the obstruction to belonging to the previous span. In products the
highest coordinate differs from the product of the highest coordinates
by the binomial coefficient. No factorial is inverted.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Submodule

variable (S : Type*) [CommRing S]

local notation "D" => DividedPowerAlgebra S S
local notation "γ" => fun k ↦ dp S k (1 : S)
local notation "F" => fun n ↦ span S ((γ) '' Set.Iic n)

/-- The coordinate of the n-th divided power of the basis vector. -/
def rankOneCoeff (n : ℕ) : D →ₗ[S] S := (basisDpAtOne S).coord n

theorem rankOneCoeff_apply (n : ℕ) (x : D) :
    rankOneCoeff S n x = (basisDpAtOne S).repr x n := by rfl

@[simp]
theorem rankOneCoeff_dp (i j : ℕ) :
    rankOneCoeff S i (dp S j (1 : S)) = if j = i then 1 else 0 := by
  rw [rankOneCoeff_apply, ← basisDpAtOne_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · rw [h]
  · simp [h, Ne.symm h]

/-- The finite span is characterized by vanishing of all higher coordinates. -/
theorem mem_span_dp_iff_forall_rankOneCoeff_eq_zero {x : D} {n : ℕ} :
    x ∈ (F) n ↔ ∀ i, n < i → rankOneCoeff S i x = 0 := by
  have he : (γ) = ⇑(basisDpAtOne S) := funext fun i ↦ (basisDpAtOne_apply S i).symm
  dsimp only
  rw [he, Module.Basis.mem_span_image]
  constructor
  · intro h i hi
    by_contra hne
    rw [rankOneCoeff_apply] at hne
    exact hi.not_ge (h (Finsupp.mem_support_iff.mpr hne))
  · intro h i hi
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (h i (lt_of_not_ge hn))

/-- Exactly one coordinate must vanish in order to lower the degree by one. -/
theorem rankOneCoeff_succ_eq_zero_iff {x : D} {n : ℕ} (hx : x ∈ (F) (n + 1)) :
    rankOneCoeff S (n + 1) x = 0 ↔ x ∈ (F) n := by
  rw [mem_span_dp_iff_forall_rankOneCoeff_eq_zero] at hx ⊢
  refine ⟨fun h i hi ↦ ?_, fun h ↦ h _ n.lt_succ_self⟩
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | h'
  · exact h
  · exact hx _ h'

private theorem rankOneCoeff_dp_mul_dp {i j m n : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    rankOneCoeff S (m + n) ((γ) i * (γ) j) =
      (m + n).choose m • (rankOneCoeff S m ((γ) i) * rankOneCoeff S n ((γ) j)) := by
  dsimp only
  rw [dp_mul, map_nsmul, rankOneCoeff_dp, rankOneCoeff_dp, rankOneCoeff_dp]
  by_cases ei : i = m
  · subst i
    by_cases h : j = n <;> simp [h]
  · have h := Nat.add_lt_add_of_lt_of_le (hi.lt_of_ne ei) hj
    simp [ei, h.ne]

/-- Multiplication of top coefficients uses the divided power convention. -/
theorem rankOneCoeff_mul_of_mem_span_dp {m n : ℕ} {x y : D}
    (hx : x ∈ (F) m) (hy : y ∈ (F) n) :
    rankOneCoeff S (m + n) (x * y) =
      (m + n).choose m • (rankOneCoeff S m x * rankOneCoeff S n y) := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    induction hy using span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact rankOneCoeff_dp_mul_dp S hi hj
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add, smul_add]
    | smul a b _ h => rw [mul_smul_comm, map_smul, h, map_smul, mul_smul_comm, smul_comm]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul, smul_add]
  | smul a b _ h => rw [smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc, smul_comm]

end DividedPowerAlgebra
