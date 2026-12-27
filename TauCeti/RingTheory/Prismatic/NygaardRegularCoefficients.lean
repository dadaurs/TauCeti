/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardEvaluationRange
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Lifting independence from the residue fibre

If a relation divisible by the parameter has divisible coefficients,
the same is true for every power. In particular the family is
independent over separated coefficients.
-/

public noncomputable section

open Ideal AdicCompletion

namespace TauCeti.Prismatic.Nygaard

section

variable {S L ι : Type*} [CommRing S] [CommRing L] [Algebra S L] {g : ι → L}
  (p : ℕ) (hp : IsLeftRegular (p : L))
  (h : ∀ (s : Finset ι) (c : ι → S), (p : L) ∣ ∑ i ∈ s, c i • g i →
    ∀ i ∈ s, (p : S) ∣ c i)

include hp h in
theorem pow_dvd_coefficients (n : ℕ) (s : Finset ι) (c : ι → S)
    (hc : (p : L) ^ n ∣ ∑ i ∈ s, c i • g i) :
    ∀ i ∈ s, (p : S) ^ n ∣ c i := by
  classical
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hd := h s c ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans hc)
    choose! r hr using hd
    have he : ∑ i ∈ s, c i • g i = p * ∑ i ∈ s, r i • g i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hr i hi, mul_smul, Algebra.smul_def, map_natCast]
    rw [he, pow_succ'] at hc
    obtain ⟨z, hz⟩ := hc
    rw [mul_assoc] at hz
    have hh := ih r ⟨z, hp hz⟩
    intro i hi
    rw [hr i hi, pow_succ']
    exact mul_dvd_mul_left _ (hh i hi)

include hp h in
theorem independent_of_dvd_coefficients [IsHausdorff (span {(p : S)}) S] :
    LinearIndependent S g := by
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  refine (IsHausdorff.eq_iff_smodEq (I := span {(p : S)})).mpr fun n ↦ ?_
  rw [TauCeti.sModEq_span_singleton_pow_iff, sub_zero]
  exact pow_dvd_coefficients p hp h n s c (by rw [hc]; exact dvd_zero _) i hi

end

universe u

variable {R L : Type u} [CommRing R] [CommRing L] (p : ℕ)
  [IsAdicComplete (span {(p : L)}) L] (f : R →+* L)

local notation "C" => AdicCompletion (span (singleton (p : R))) R

theorem completedEvaluation_reflects (hr : ∀ a, (p : L) ∣ f a → (p : R) ∣ a) (x : C)
    (hx : (p : L) ∣ completedEvaluation p f x) : (p : C) ∣ x := by
  obtain ⟨a, y, rfl⟩ := completedEvaluation_approx p x
  rw [map_add, map_mul, map_natCast, completedEvaluation, liftOfComplete_algebraMap] at hx
  have ha := hr a ((dvd_add_left (dvd_mul_right _ _)).mp hx)
  exact dvd_add (by simpa only [map_natCast] using map_dvd (algebraMap R C) ha)
    (dvd_mul_right _ _)

end TauCeti.Prismatic.Nygaard
