/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionDense
public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionModel
public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionSteps
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pi

-- Compute coordinates of finite linear combinations.
import all TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionSteps

/-!
# Finite precision tests for the divided images

At precision `p^m`, only coordinates above the cutoff need to be
tested. The test is the same for the polynomial presentation and
for the integral divided image. Passing to all precisions exhibits
the divided images as closures of the polynomial steps.
-/

public noncomputable section

open Ideal

universe v

namespace TauCeti.Prism.Hom.QuantumBasis

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  {f : Hom P Q} {d : P.Orientation} {q : R} {Y : Perfection A p} {u : exponents p → A}
  (b : f.QuantumBasis d q Y u) (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

local notation "δ" => d.map f
local notation "K" => (R ⧸ span (singleton d.gen))
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "T" => AddMonoidAlgebra K (exponents p)
local notation "X" => span (singleton (variableOne p K))
local notation "B" => AdicCompletion (span (singleton (p : T ⧸ X))) (T ⧸ X)

variable {x : A} (hx : Y.val 0 ^ p = (d.map f).gen * x)

local notation "𝒢" => b.dividedPower ht hx

local notation "E" => b.dividedCoordinates hR ht hx
local notation "W" => b.dividedImageOver hR ht
local notation "α" => quotientRebase d.ideal_eq (T ⧸ X)
local notation "D" => b.polynomialExhaustion hR ht hx

attribute [local instance] stepAlgebra

theorem dividedCoordinates_linearCombination (c : ℕ →₀ B) (i : ℕ) :
    letI := (b.completedEval ht).toAlgebra
    (E (Finsupp.linearCombination B 𝒢 c) : ℕ → B) i = c i := by
  let := (b.completedEval ht).toAlgebra
  let := (IsAdicComplete.span_natCast_iff (R := B) (S := L) p).mpr (complete_reduction ht (δ))
  exact familyCoordinates_linearCombination (g := 𝒢) p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx) (b.dividedPower_span_mod hR ht hx) c i

theorem pow_dvd_iff_dividedCoordinates (m : ℕ) (z : L) :
    (p : L) ^ m ∣ z ↔ ∀ i, (p : B) ^ m ∣ (E z : ℕ → B) i := by
  let := (b.completedEval ht).toAlgebra
  let := (IsAdicComplete.span_natCast_iff (R := B) (S := L) p).mpr (complete_reduction ht (δ))
  exact pow_dvd_iff_familyCoordinates (g := 𝒢) p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx) (b.dividedPower_span_mod hR ht hx) m z

/-- Truncation in divided-power coordinates, with codomain the actual image. -/
def truncateDivided (n : ℕ) :
    letI := (b.completedEval ht).toAlgebra
    L →ₗ[B] W n := by
  let := (b.completedEval ht).toAlgebra
  let c (z : L) : ℕ →₀ B :=
    Finsupp.ofSupportFinite (fun i ↦ if i ≤ n then (E z : ℕ → B) i else 0)
      ((Set.finite_Iic n).subset (fun i hi ↦ by_contra fun hn ↦ hi (ite_eq_right hn)))
  let F := Finsupp.linearCombination B (𝒢)
  have h (z : L) (i : ℕ) : (E (F (c z)) : ℕ → B) i =
      if i ≤ n then (E z : ℕ → B) i else 0 :=
    b.dividedCoordinates_linearCombination hR ht hx (c z) i
  refine ⟨⟨fun z ↦ ⟨F (c z), (b.dividedImageOver_mem hR ht n _).mpr
    ((b.mem_dividedImage_iff_coordinates hR ht hx n _).mpr
      fun i hi ↦ (h z i).trans (ite_eq_right (not_le.mpr hi)))⟩, ?_⟩, ?_⟩
  · intro x y
    apply Subtype.ext
    change F (c (x + y)) = F (c x) + F (c y)
    apply (E).injective
    refine Subtype.ext (funext fun i ↦ ?_)
    simp only [map_add, Submodule.coe_add, Pi.add_apply, h]
    split
    · rfl
    · exact (zero_add _).symm
  · intro a x
    apply Subtype.ext
    change F (c (a • x)) = a • F (c x)
    apply (E).injective
    refine Subtype.ext (funext fun i ↦ ?_)
    simp only [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, h]
    split
    · rfl
    · exact (smul_zero a).symm

theorem truncateDivided_apply (n : ℕ) (z : L) (i : ℕ) :
    (E (b.truncateDivided hR ht hx n z : L) : ℕ → B) i =
      if i ≤ n then (E z : ℕ → B) i else 0 := by
  let := (b.completedEval ht).toAlgebra
  unfold truncateDivided
  exact b.dividedCoordinates_linearCombination hR ht hx _ i

theorem truncateDivided_of_mem (n : ℕ) (z : L) (hz : z ∈ (δ).dividedImage n) :
    (b.truncateDivided hR ht hx n z : L) = z := by
  let := (b.completedEval ht).toAlgebra
  apply (E).injective
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [truncateDivided_apply]
  split
  · rfl
  next hi =>
    exact ((b.mem_dividedImage_iff_coordinates hR ht hx n z).mp hz i (not_le.mp hi)).symm

theorem dividedImage_mod_pow_iff (n m : ℕ) (z : L) :
    (∃ y : L, y ∈ (δ).dividedImage n ∧ (p : L) ^ m ∣ z - y) ↔
      ∀ i > n, (p : B) ^ m ∣ (E z : ℕ → B) i := by
  let := (b.completedEval ht).toAlgebra
  constructor
  · rintro ⟨y, hy, h⟩ i hi
    have h' := (b.pow_dvd_iff_dividedCoordinates hR ht hx m _).mp h i
    rwa [map_sub, Submodule.coe_sub, Pi.sub_apply,
      (b.mem_dividedImage_iff_coordinates hR ht hx n y).mp hy i hi, sub_zero] at h'
  · intro hz
    let y := b.truncateDivided hR ht hx n z
    refine ⟨y, (b.dividedImageOver_mem hR ht n _).mp y.property,
      (b.pow_dvd_iff_dividedCoordinates hR ht hx m _).mpr fun i ↦ ?_⟩
    rw [map_sub, Submodule.coe_sub, Pi.sub_apply, truncateDivided_apply]
    split
    · rw [sub_self]
      exact dvd_zero _
    next hi =>
      rw [sub_zero]
      exact hz i (not_le.mp hi)

theorem polynomial_mod_pow_iff (n m : ℕ) (z : L) :
    letI := α
    (∃ y ∈ ((D).step n).map (D).map, (p : L) ^ m ∣ z - y) ↔
      ∀ i > n, (p : B) ^ m ∣ (E z : ℕ → B) i := by
  let := α
  rw [← b.dividedImage_mod_pow_iff hR ht hx]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, b.polynomialExhaustion_le hR ht hx n y hy, h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨v, hv, h'⟩ := b.polynomialExhaustion_approx hR ht hx n m y hy
    exact ⟨v, hv, by simpa only [sub_add_sub_cancel] using dvd_add h h'⟩

theorem polynomialExhaustion_closed :
    letI := α
    f.PresentsClosedSteps d (D) (δ).dividedImage := by
  let := α
  intro n z
  refine ⟨fun hz m ↦ b.polynomialExhaustion_approx hR ht hx n m z hz, fun h ↦ ?_⟩
  apply (b.mem_dividedImage_iff_coordinates hR ht hx n z).mpr
  intro i hi
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : B)})).mpr
  intro m
  rw [TauCeti.sModEq_span_singleton_pow_iff, sub_zero]
  exact (b.polynomial_mod_pow_iff hR ht hx n m z).mp (h m) i hi

end TauCeti.Prism.Hom.QuantumBasis
