/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumSpan

-- Induct on membership in the span over the completed quotient.
import all TauCeti.RingTheory.Prismatic.NygaardDividedSpan

/-!
# Intrinsic description of the coordinate filtration

The filtration can be formed in the reduction using just the
degree-one coordinate, with no reference to the chosen basis.
-/

public noncomputable section

open Ideal

universe v

namespace TauCeti.Prismatic.Nygaard

variable {A : Type v} [CommRing A] (φ : A →+* A) (d x : A)

/-- Span of solutions of the divided power equations up to order `n`.
In a transversal prism each of these equations has at most one solution. -/
def integralStep (n : ℕ) : Submodule A (twist φ (A ⧸ span {d})) :=
  Submodule.span A {z | ∃ i ≤ n, (i.factorial : A ⧸ span {d}) *
    (show A ⧸ span {d} from z) = Ideal.Quotient.mk (span {d}) (x ^ i)}

end TauCeti.Prismatic.Nygaard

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

theorem coordinateStep_eq_integralStep (n : ℕ) :
    b.coordinateStep hR ht hx n = integralStep ψ (δ).gen x n := by
  let := (b.completedEval ht).toAlgebra
  apply le_antisymm
  · intro z hz
    have hm := (b.coordinateStep_mem hR ht hx n z).mp hz
    change (show L from z) ∈ dividedSpan B (b.dividedPower ht hx) n at hm
    suffices ∀ t : L, t ∈ dividedSpan B (b.dividedPower ht hx) n →
        t ∈ integralStep ψ (δ).gen x n from this z hm
    intro t h
    induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, hi, rfl⟩ := ha
      exact Submodule.subset_span ⟨i, hi, b.factorial_mul_dividedPower ht hx i⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have hr : b.completedEval ht r ∈ Set.range G := by
        rw [← b.completedEval_range hR ht]
        exact Set.mem_range_self _
      obtain ⟨s, hs⟩ := hr
      change b.completedEval ht r * a ∈ integralStep ψ (δ).gen x n
      rw [← hs]
      exact Submodule.smul_mem _ s ha
  · apply Submodule.span_le.mpr
    rintro z ⟨i, hi, hz⟩
    have he := (b.existsUnique_divided_power ht hx i).unique hz
      (b.factorial_mul_dividedPower ht hx i)
    change (show L from z) = _ at he
    apply (b.coordinateStep_mem hR ht hx n z).mpr
    rw [he]
    exact mem_dividedSpan B _ hi

include b hR ht hx in
theorem integralStep_cyclic :
    CyclicDividedGrades ψ (δ).gen x (integralStep ψ (δ).gen x) := by
  rw [← funext (b.coordinateStep_eq_integralStep hR ht hx)]
  exact b.coordinateStep_cyclic hR ht hx

end TauCeti.Prism.Hom.QuantumBasis
