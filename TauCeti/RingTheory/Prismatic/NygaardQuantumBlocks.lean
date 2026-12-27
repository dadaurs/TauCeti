/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumShift
public import TauCeti.RingTheory.Prismatic.NygaardIndependentBlocks
public import TauCeti.RingTheory.Prismatic.NygaardRegularCoefficients

-- Use the specific coefficient action and the lift defining completed evaluation.
import all TauCeti.RingTheory.Prismatic.NygaardQuantumFirstQuotient
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Coefficients in a finite relation among integral divided powers

The reduction of each coefficient belongs to the zeroth block.
The translated blocks are independent, so a relation divisible by
`p` has all coefficients divisible by `p`.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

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
local notation "ψ" => DeltaRing.frobenius p A
local notation "G" => RingHom.comp (Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))) ψ
local notation "X" => span (singleton (variableOne p K))

local notation "B" => AdicCompletion (span (singleton (p : T ⧸ X))) (T ⧸ X)

local notation "V" => twist ψ L
local notation "π" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))

variable {x : A} (hx : Y.val 0 ^ p = (d.map f).gen * x)

local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "F" => Ideal.Quotient.factor (le_sup_right :
  span (singleton (Orientation.gen δ)) ≤ J)
local notation "E" => f.coordinateEval d Y

attribute [local instance] weightResidueAlgebra

include hR in
theorem residueCoefficient_mem {e : R} {U : exponents p → A}
    (a : f.WeightPresentation d e weight u U) (c : B) :
    F (b.completedEval ht c) ∈ Submodule.span (R ⧸ I)
      ((fun i ↦ Ideal.Quotient.mk (J) (U i)) '' {i | weight i = 0}) := by
  have hh : b.completedEval ht c ∈ Set.range G := by
    rw [← b.completedEval_range hR ht]
    exact Set.mem_range_self _
  obtain ⟨z, hz⟩ := hh
  obtain ⟨w, y, hy⟩ := b.evalQuotient_approx hR ht z
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hp : F (p : L) = 0 := (factor_zero_iff p _).mpr (dvd_refl _)
  rw [← hz, hy, map_add, map_mul, hp, zero_mul, add_zero, b.evalQuotient_mk]
  obtain he := sum_coeff_single t
  rw [← he, Finsupp.sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : weight i = 0
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (t.coeff i)
    have hu := a.diagonal i
    rw [hi, pow_zero, one_mul] at hu
    rw [← hr, b.coordinateEval_low i hi, ← hu, Ideal.Quotient.factor_mk,
      ← f.weightResidue_smul d r (U i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [b.coordinateEval_high ht i hi, map_zero]
    exact Submodule.zero_mem _

include hR in
theorem dividedPower_coefficients (s : Finset ℕ) (c : ℕ → B)
    (hc : (p : L) ∣ ∑ i ∈ s, b.completedEval ht (c i) * b.dividedPower ht hx i) :
    ∀ i ∈ s, (p : B) ∣ c i := by
  obtain ⟨e, t, a⟩ := b.diagonal hR ht
  let U (i : exponents p) := f (t i) * u (scale p i)
  let g (n : ℕ) := F (b.dividedPower ht hx n)
  let l (n : ℕ) := F (b.completedEval ht (c n))
  have hl (n : ℕ) := b.residueCoefficient_mem hR ht a.presentation (c n)
  have hg (n : ℕ) (i : exponents p) (hi : weight i = 0) :
      Ideal.Quotient.mk (J) (U i) * g n =
        Ideal.Quotient.mk (J) (U (i + fraction p 0 n)) := by
    have h := congrArg (F) (b.dividedPower_shift ht hx a.presentation i hi n)
    rw [map_mul] at h
    exact h
  have he : ∑ i ∈ s, l i * g i = 0 := by
    have hh := (factor_zero_iff p _).mpr hc
    rw [map_sum] at hh
    simp_rw [map_mul] at hh
    exact hh
  intro i hi
  have hh := independent_blocks a.presentation.independent weight
    (fun n j ↦ j + fraction p 0 n) g (fun _ _ _ h ↦ add_right_cancel h)
    (fun n j hj ↦ by rw [weight_add_integer, hj, zero_add]) hg hl he hi
  let := complete_reduction ht (δ)
  exact completedEvaluation_reflects p _ (b.evalQuotient_reflects hR ht) _
    ((factor_zero_iff p _).mp hh)

include hR in
theorem dividedPower_independent :
    letI := (b.completedEval ht).toAlgebra
    LinearIndependent B (b.dividedPower ht hx) := by
  let := (b.completedEval ht).toAlgebra
  exact independent_of_dvd_coefficients p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx)

include hR in
theorem dividedPower_coefficients_pow (n : ℕ) (s : Finset ℕ) (c : ℕ → B)
    (hc : (p : L) ^ n ∣ ∑ i ∈ s, b.completedEval ht (c i) * b.dividedPower ht hx i) :
    ∀ i ∈ s, (p : B) ^ n ∣ c i := by
  let := (b.completedEval ht).toAlgebra
  exact pow_dvd_coefficients p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx) n s c hc

end TauCeti.Prism.Hom.QuantumBasis
