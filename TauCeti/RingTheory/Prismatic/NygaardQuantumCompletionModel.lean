/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletion
public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionPolynomial
public import TauCeti.RingTheory.Prismatic.NygaardPrismExhaustion

-- Compare the polynomial evaluation with its extension to the completion.
import all TauCeti.RingTheory.Prismatic.NygaardQuantumFirstQuotient
import all TauCeti.RingTheory.Prismatic.NygaardDividedSpan

/-!
# A flat polynomial presentation of the divided-power filtration

Use the ordinary quotient before completing the coordinate algebra.
The image of each term is contained in the corresponding divided
Frobenius image and agrees with it modulo every power of `p`. This
requires no flatness statement for the completed coordinate algebra.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {R : Type*} [CommRing R] {I J : Ideal R} (h : I = J)
  (S : Type*) [CommRing S] [Algebra (R ⧸ J) S]

/-- Change from the quotient by an oriented generator to the quotient
by the corresponding ideal. -/
@[expose, instance_reducible] def quotientRebase : Algebra (R ⧸ I) S :=
  h.symm ▸ (inferInstance : Algebra (R ⧸ J) S)

theorem quotientRebase_mk (r : R) :
    letI := quotientRebase h S
    algebraMap (R ⧸ I) S (Ideal.Quotient.mk I r) =
      algebraMap (R ⧸ J) S (Ideal.Quotient.mk J r) := by
  subst I
  rfl

theorem quotientRebase_flat [hS : Module.Flat (R ⧸ J) S] :
    letI := quotientRebase h S
    Module.Flat (R ⧸ I) S := by
  subst I
  exact hS

end TauCeti.Prismatic.Nygaard.Coordinate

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

local notation "S" => (T ⧸ X)
local notation "R₀" => (R ⧸ P.ideal)
local notation "ι" => algebraMap S B

attribute [local instance] stepAlgebra

theorem completedEval_algebraMap (a : S) :
    b.completedEval ht (ι a) = b.evalQuotient ht a := by
  let := complete_reduction ht (δ)
  exact AdicCompletion.liftOfComplete_algebraMap _ _ _

private theorem approx_scalar (c : B) : ∃ a, (p : B) ∣ c - ι a := by
  obtain ⟨a, z, rfl⟩ := completedEvaluation_approx p c
  exact ⟨a, z, add_sub_cancel_left _ _⟩

include hR in
theorem polynomial_coefficients :
    letI := (b.evalQuotient ht).toAlgebra
    ∀ (s : Finset ℕ) (c : ℕ → S), (p : L) ∣ ∑ i ∈ s, c i • 𝒢 i →
      ∀ i ∈ s, (p : S) ∣ c i := by
  let := (b.evalQuotient ht).toAlgebra
  let := (b.completedEval ht).toAlgebra
  exact coefficients_of_reflects (g := 𝒢) p (ι) (b.completedEval_algebraMap ht)
    (b.evalQuotient_reflects hR ht) (b.dividedPower_coefficients hR ht hx)

include hR in
theorem polynomial_span_mod :
    letI := (b.evalQuotient ht).toAlgebra
    ∀ z : L, ∃ y ∈ Submodule.span S (Set.range 𝒢), (p : L) ∣ z - y := by
  let := (b.evalQuotient ht).toAlgebra
  let := (b.completedEval ht).toAlgebra
  exact span_surjective_mod_of_scalar_approx p (ι) (b.completedEval_algebraMap ht)
    approx_scalar _ (b.dividedPower_span_mod hR ht hx)

local notation "α" => quotientRebase d.ideal_eq S

private theorem polynomial_tower :
    letI := α
    letI := (b.evalQuotient ht).toAlgebra
    IsScalarTower R₀ S L := by
  let := α
  let := (b.evalQuotient ht).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientRebase_mk d.ideal_eq, ← Ideal.Quotient.mk_algebraMap]
  change _ = b.evalQuotient ht (Ideal.Quotient.mk X (single 0 (Ideal.Quotient.mk _ r)))
  rw [b.evalQuotient_mk, coordinateEval_single, coordinateCoefficients_mk, value_zero,
    map_one, map_one, mul_one]
  rfl

private theorem polynomial_flat :
    letI := α
    Module.Flat R₀ S := by
  let := monomialQuotient_free K (fraction p 0 1)
  exact quotientRebase_flat d.ideal_eq S

/-- A flat exhaustion by polynomials in the divided powers over the
ordinary coordinate quotient. -/
def polynomialExhaustion :
    letI := α
    FlatExhaustion (p : R₀) (ℕ →₀ S) L :=
  letI := α
  letI := (b.evalQuotient ht).toAlgebra
  letI := b.polynomial_tower ht
  letI := polynomial_flat (d := d)
  familyExhaustion R₀ (g := 𝒢) p (regular_reduction ht (δ))
    (b.polynomial_coefficients hR ht hx) (b.polynomial_span_mod hR ht hx)

local notation "a" => b.polynomialExhaustion hR ht hx

theorem polynomialExhaustion_mem (n : ℕ) (z : L) :
    letI := α
    letI := (b.evalQuotient ht).toAlgebra
    z ∈ ((a).step n).map (a).map ↔ z ∈ dividedSpan S 𝒢 n := by
  let := α
  let := (b.evalQuotient ht).toAlgebra
  let := b.polynomial_tower ht
  let := polynomial_flat (d := d)
  rw [polynomialExhaustion, familyExhaustion_image]
  rfl

theorem polynomialExhaustion_approx (n m : ℕ) (z : L) (hz : z ∈ (δ).dividedImage n) :
    letI := α
    ∃ y ∈ ((a).step n).map (a).map, (p : L) ^ m ∣ z - y := by
  let := α
  let := (b.evalQuotient ht).toAlgebra
  let := (b.completedEval ht).toAlgebra
  rw [b.dividedImage_eq_coordinateStep hR ht hx, b.coordinateStep_mem hR ht hx] at hz
  obtain ⟨y, hy, he⟩ := span_scalar_approx p (ι) (b.completedEval_algebraMap ht)
    approx_scalar (𝒢 '' Set.Iic n) m z hz
  exact ⟨y, (b.polynomialExhaustion_mem hR ht hx n y).mpr hy, he⟩

theorem polynomialExhaustion_le (n : ℕ) (z : L) :
    letI := α
    z ∈ ((a).step n).map (a).map → z ∈ (δ).dividedImage n := by
  let := α
  let := (b.evalQuotient ht).toAlgebra
  let := (b.completedEval ht).toAlgebra
  rw [b.polynomialExhaustion_mem hR ht hx, b.dividedImage_eq_coordinateStep hR ht hx,
    b.coordinateStep_mem hR ht hx, dividedSpan, dividedSpan]
  intro hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hy hw => exact Submodule.add_mem _ hy hw
  | smul c y _ hy =>
    change b.evalQuotient ht c * y ∈ _
    rw [← b.completedEval_algebraMap ht]
    exact Submodule.smul_mem _ (ι c) hy

end TauCeti.Prism.Hom.QuantumBasis
