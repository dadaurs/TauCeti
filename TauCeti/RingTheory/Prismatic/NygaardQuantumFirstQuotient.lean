/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumRange

/-!
# The completed coordinate quotient as a subring of the reduction

In the transversal case the shifted coordinate evaluation embeds the
completed quotient by the original variable. Its image equals the
Frobenius image, with no closed-image hypothesis.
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
local notation "ψ" => DeltaRing.frobenius p A
local notation "G" => RingHom.comp (Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))) ψ
local notation "X" => span (singleton (variableOne p K))

local notation "B" => AdicCompletion (span (singleton (p : T ⧸ X))) (T ⧸ X)

include ht in
theorem regular_reduction (o : Q.Orientation) :
    IsLeftRegular (p : A ⧸ span {o.gen}) := by
  have h := Q.isTransversal_iff.mp ht
  rw [o.ideal_eq] at h
  exact h

include ht in
theorem complete_reduction (o : Q.Orientation) :
    IsAdicComplete (span {(p : A ⧸ span {o.gen})}) (A ⧸ span {o.gen}) := by
  have h := Q.isDerivedComplete.quotient_of_fg Q.isDerivedComplete
    (Submodule.fg_span_singleton o.gen)
  have hc : IsDerivedComplete (span {(p : A ⧸ span {o.gen})}) (A ⧸ span {o.gen}) := by
    simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using
      (isDerivedComplete_map_iff (S := A ⧸ span {o.gen})).mpr (h.of_le
        (show span {(p : A)} ≤ _ from le_sup_left))
  apply hc.isAdicComplete_span_singleton_of_bounded_torsion (k := 0)
  intro x hx
  rw [pow_one, smul_eq_mul] at hx
  rw [pow_zero, one_smul]
  exact regular_reduction ht o (hx.trans (mul_zero _).symm)

/-- Evaluation of the shifted coordinate on the completed quotient. -/
def completedEval : B →+* L :=
  letI := complete_reduction ht (δ)
  completedEvaluation p (b.evalQuotient ht)

include hR in
theorem completedEval_injective : Function.Injective (b.completedEval ht) := by
  let := complete_reduction ht (δ)
  exact completedEvaluation_injective p _ (regular_reduction ht (δ))
    (b.evalQuotient_reflects hR ht)

include hR in
theorem completedEval_range : Set.range (b.completedEval ht) = Set.range G := by
  let := complete_reduction ht (δ)
  exact completedEvaluation_range p _ G (Q.isDerivedComplete.of_le le_sup_left)
    (b.evalQuotient_in_range hR ht) (b.evalQuotient_approx hR ht)

end TauCeti.Prism.Hom.QuantumBasis
