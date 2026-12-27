/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicDilation

/-!
# Contracting the weights outside the image of dilation

A weight outside the p-divisible sublattice has at least one coordinate
whose q-integer divides the chosen scalar. Selecting one such coordinate for each weight
gives diagonal operators whose sum against the derivatives is the scaled projector
onto the complement of the p-divisible summand.
-/

public noncomputable section

namespace TauCeti.QTorus

open AddMonoidAlgebra QCrys CategoryTheory

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
  (q : Rˣ) (p : ℕ) (ι : Type*)

local notation "B" => I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))
local notation "E" => scaleExponent p ι

theorem mem_range_scaleExponent (m : ι → ℤ) :
    m ∈ Set.range E ↔ ∀ i, (p : ℤ) ∣ m i := by
  constructor
  · rintro ⟨z, rfl⟩ i
    rw [scaleExponent_apply]
    exact dvd_mul_right _ _
  · intro h
    choose z hz using h
    exact ⟨z, funext fun i ↦ (scaleExponent_apply p ι z i).trans (hz i).symm⟩

variable (hp : p ≠ 0)

local notation "V" => completedRestriction I E (scaleExponent_injective p ι hp)

theorem adicDilation_factorization [Fintype ι] (c : R)
    (hu : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → laurentQInteger q n ∣ c) :
    ∃ w : ι → (ι → ℤ) → R, ∀ x : B,
      ∑ i, completedDiagonal I (w i) (adicLogDerivative I q i x) =
        c • (x - adicDilation I p ι ((V) x)) := by
  classical
  have h (m : ι → ℤ) : ∃ w : ι → R, ∑ i, w i * laurentQInteger q (m i) =
      if m ∈ Set.range E then 0 else c := by
    split
    · exact ⟨0, by simp⟩
    · rename_i hm
      rw [mem_range_scaleExponent, not_forall] at hm
      obtain ⟨i, hi⟩ := hm
      obtain ⟨b, hb⟩ := hu (m i) hi
      refine ⟨Pi.single i b, ?_⟩
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, mul_comm, ← hb]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
  choose w hw using h
  refine ⟨fun i m ↦ w m i, fun x ↦ ?_⟩
  apply completedCoeff_ext I
  intro m
  simp only [map_sum, completedCoeff_completedDiagonal, completedCoeff_adicLogDerivative,
    map_smul, smul_eq_mul, map_sub, ← mul_assoc, ← Finset.sum_mul, hw]
  rw [adicDilation_apply]
  split
  · rename_i hm
    obtain ⟨z, rfl⟩ := hm
    rw [completedCoeff_mapDomain I E (scaleExponent_injective p ι hp),
      completedCoeff_restriction, sub_self, mul_zero, zero_mul]
  · rename_i hm
    rw [completedCoeff_mapDomain_of_notMem I E hm, sub_zero]

variable [LinearOrder ι] [Finite ι]

theorem quasiIso_adicDilationMap_of_dvd
    (ha : IsSMulRegular R (laurentQInteger q (p : ℤ)))
    (hu : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → laurentQInteger q n ∣ laurentQInteger q (p : ℤ)) :
    QuasiIso (adicDilationMap I q p ι ha hp) := by
  let := Fintype.ofFinite ι
  obtain ⟨w, hw⟩ := adicDilation_factorization I q p ι hp _ hu
  rw [adicDilationMap_eq]
  refine quasiIso_koszulPrincipalDecalageLift (adicDilation I p ι).toLinearMap (V)
    (fun i j _ ↦ adicLogDerivative_commute I (q ^ p) i j)
    (fun i j _ ↦ adicLogDerivative_commute I q i j)
    (isSMulRegular_completed I ha) (isSMulRegular_completed I ha)
    (adicLogDerivative_dilation I q p ι hp) (restriction_adicLogDerivative I q p ι hp) ?_
    (fun i ↦ completedDiagonal I (w i)) ?_ hw
  · intro x
    change (V) (adicDilation I p ι x) = _
    rw [adicDilation_apply, completedRestriction_mapDomain]
  · intro i j
    apply LinearMap.ext
    intro x
    apply completedCoeff_ext I
    intro m
    simp only [mul_apply_eq_comp, completedCoeff_adicLogDerivative,
      completedCoeff_completedDiagonal, mul_left_comm]

end TauCeti.QTorus
