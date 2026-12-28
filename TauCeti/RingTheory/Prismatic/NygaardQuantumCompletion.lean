/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumBlocks
public import TauCeti.RingTheory.Prismatic.NygaardCompletedFamily
import TauCeti.RingTheory.AdicCompletion.Basic

-- Use the coefficient action on the residue special fibre.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# The completed divided-power basis over the coordinate quotient

For the one-coordinate calculation of Bhatt–Scholze, Lemma 12.7, the
reduction of the transversal prism is the completed free module on the
integral divided powers. The coefficient ring is the completed coordinate
quotient, acting through shifted evaluation. Splitting each index into
a fractional part and an integer supplies generation on the special fibre.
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

local notation "ψ" => DeltaRing.frobenius p A
local notation "π" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))
local notation "G" => RingHom.comp π ψ
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "F" => Ideal.Quotient.factor (le_sup_right :
  span (singleton (Orientation.gen δ)) ≤ J)

attribute [local instance] weightResidueAlgebra

include hR in
/-- The divided monomial of integral weight `n` is a coefficient times
the `n`th divided power. The coefficient comes from the fractional part. -/
theorem exists_mul_dividedPower {e : R} {U : exponents p → A}
    (a : f.WeightPresentation d e weight u U) (i : exponents p) :
    ∃ c : B, b.completedEval ht c * 𝒢 (weight i) = π (U i) := by
  obtain ⟨j, hj, he⟩ := exists_remainder i
  have hu := a.diagonal j
  rw [hj, pow_zero, one_mul] at hu
  have hm : π (U j) ∈ Set.range (b.completedEval ht) := by
    rw [b.completedEval_range hR ht, hu]
    exact ⟨u j, rfl⟩
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, by rw [hc, b.dividedPower_shift ht hx a j hj, fraction_eq_nsmul, he]⟩

include hR in
/-- The integral divided powers span the reduction modulo `p`. -/
theorem dividedPower_span_mod :
    letI := (b.completedEval ht).toAlgebra
    ∀ z : L, ∃ y ∈ Submodule.span B (Set.range 𝒢), (p : L) ∣ z - y := by
  let := (b.completedEval ht).toAlgebra
  obtain ⟨e, t, a⟩ := b.diagonal hR ht
  let U (i : exponents p) := f (t i) * u (scale p i)
  let W := Submodule.span B (Set.range 𝒢)
  have h : ∀ z ∈ Submodule.span (R ⧸ I) (Set.range (fun i ↦ Ideal.Quotient.mk J (U i))),
      ∃ y ∈ W, F y = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      obtain ⟨c, hc⟩ := b.exists_mul_dividedPower hR ht hx a.presentation i
      refine ⟨π (U i), ?_, Ideal.Quotient.factor_mk _ _⟩
      change b.completedEval ht c * _ = π (U i) at hc
      rw [← hc]
      exact W.smul_mem c (Submodule.subset_span (Set.mem_range_self _))
    | zero => exact ⟨0, W.zero_mem, map_zero _⟩
    | add z w _ _ hz hw =>
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨y + v, W.add_mem hy hv, map_add _ _ _⟩
    | smul r z _ hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨t, rfl⟩ := hR.bijective.surjective s
      have hm : G (f t) ∈ Set.range (b.completedEval ht) := by
        rw [b.completedEval_range hR ht]
        exact Set.mem_range_self _
      obtain ⟨c, hc⟩ := hm
      refine ⟨_, W.smul_mem c hy, ?_⟩
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
      change F (b.completedEval ht c * π y') = _
      rw [hc, RingHom.comp_apply, ← map_mul, Ideal.Quotient.factor_mk,
        Ideal.Quotient.factor_mk, f.weightResidue_smul d, f.map_frobenius]
  intro z
  obtain ⟨y, hy, he⟩ := h (F z) (a.span_divided.ge Submodule.mem_top)
  exact ⟨y, hy, (factor_zero_iff p _).mp (by rw [map_sub, he, sub_self])⟩

local notation "H" => span (singleton (p : B))

/-- The completed free module on the integral divided powers of the
degree-one coordinate is the whole reduction of the prism. -/
def dividedPowerEquiv :
    letI := (b.completedEval ht).toAlgebra
    AdicCompletion H (ℕ →₀ B) ≃ₗ[B] L :=
  letI := (b.completedEval ht).toAlgebra
  letI := (IsAdicComplete.span_natCast_iff (R := B) (S := L) p).mpr (complete_reduction ht (δ))
  completedFamilyEquiv (g := 𝒢) p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx) (b.dividedPower_span_mod hR ht hx)

theorem dividedPowerEquiv_of (c : ℕ →₀ B) :
    letI := (b.completedEval ht).toAlgebra
    b.dividedPowerEquiv hR ht hx (AdicCompletion.of H _ c) =
      Finsupp.linearCombination B 𝒢 c := by
  let := (b.completedEval ht).toAlgebra
  let := (IsAdicComplete.span_natCast_iff (R := B) (S := L) p).mpr (complete_reduction ht (δ))
  exact completedFamilyEquiv_of (g := 𝒢) p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx) (b.dividedPower_span_mod hR ht hx) c

theorem dividedPowerEquiv_single (i : ℕ) :
    b.dividedPowerEquiv hR ht hx (AdicCompletion.of H _ (Finsupp.single i 1)) = 𝒢 i := by
  let := (b.completedEval ht).toAlgebra
  rw [b.dividedPowerEquiv_of, Finsupp.linearCombination_single, one_smul]

end TauCeti.Prism.Hom.QuantumBasis
