/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumDividedPower
public import TauCeti.RingTheory.Prismatic.NygaardDividedSpan

-- Reinterpreting the scalars preserves the underlying set.
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateScalars

/-!
# The divided-power filtration over the completed coordinate ring

Construct the increasing filtration directly as finite spans over
the completed quotient by the coordinate. After changing scalars the
steps are exactly the images of graded divided Frobenius. Identifying
this model with a geometric conjugate filtration still needs the
comparison with its degree-one class and graded divided powers.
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

local notation "V" => twist ψ L
local notation "π" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))

variable {x : A} (hx : Y.val 0 ^ p = (d.map f).gen * x)

/-- The first `n+1` divided powers with coefficients in the completed
coordinate quotient, viewed in the twisted reduction. -/
def coordinateStep (n : ℕ) : Submodule A V :=
  letI := (b.completedEval ht).toAlgebra
  coordinateScalars (S := B) (φ := ψ) (d := (δ).gen) (b.completedEval_range hR ht)
    (dividedSpan B (b.dividedPower ht hx) n)

theorem coordinateStep_mem (n : ℕ) (z : L) :
    letI := (b.completedEval ht).toAlgebra
    z ∈ b.coordinateStep hR ht hx n ↔ z ∈ dividedSpan B (b.dividedPower ht hx) n := by
  rfl

theorem coordinateStep_cyclic :
    CyclicDividedGrades ψ (δ).gen x (b.coordinateStep hR ht hx) := by
  let := (b.completedEval ht).toAlgebra
  refine cyclicDividedGrades_of_coefficients (S := B) (b.completedEval_range hR ht)
    (dividedSpan B (b.dividedPower ht hx)) x
    (dividedSpan_zero_range _ _ (b.dividedPower_zero ht hx)) ?_
  intro n
  refine ⟨_, dividedSpan_succ _ _ n, ?_⟩
  rw [b.factorial_mul_dividedPower, sub_self]
  exact zero_mem _

theorem coordinateStep_good :
    GoodForSteps (δ).isRegular (fil ψ Q.ideal) (b.coordinateStep hR ht hx) := by
  have hc := b.coordinateStep_cyclic hR ht hx
  choose g hg hp using hc.succ
  exact b.good hR ht hx _ hc.zero g hg hp

theorem dividedImage_eq_coordinateStep (n : ℕ) :
    (δ).dividedImage n = b.coordinateStep hR ht hx n :=
  (goodForSteps_iff.mp (b.coordinateStep_good hR ht hx)).2 n

theorem coordinateStep_mul {m n : ℕ} {a z : L}
    (ha : a ∈ b.coordinateStep hR ht hx m) (hz : z ∈ b.coordinateStep hR ht hx n) :
    a * z ∈ b.coordinateStep hR ht hx (m + n) := by
  let := (b.completedEval ht).toAlgebra
  exact mul_mem_dividedSpan B _ (b.dividedPower_mul ht hx) ha hz

theorem coordinateStep_zero :
    (b.coordinateStep hR ht hx 0 : Set V) = (show Set V from Set.range (b.completedEval ht)) := by
  let := (b.completedEval ht).toAlgebra
  exact dividedSpan_zero_range B _ (b.dividedPower_zero ht hx)

end TauCeti.Prism.Hom.QuantumBasis
