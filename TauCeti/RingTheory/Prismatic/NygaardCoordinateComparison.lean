/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCoordinateWeights
public import TauCeti.RingTheory.Prismatic.NygaardDividedPowers
public import TauCeti.Algebra.Ring.QInteger

/-!
# The one-coordinate comparison with a divided-power filtration

For the basis in Bhatt–Scholze, Lemma 12.7, use the raw monomial
relations and the cyclotomic parameter to deduce the factorial identities
needed for the comparison. The independent filtration is specified by
its initial step, closedness, and the cyclic divided powers on its grades.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {p : ℕ} {A : Type*} [CommRing A] {ψ : A →+* A} {q d : A}
  (hq : ψ q = q ^ p) (hd : d = QCrys.qInteger q p)

include hq hd in
/-- Frobenius sends the quantum factorial to the ordinary factorial modulo `d`. -/
theorem frobenius_qFactorial_mod (n : ℕ) :
    Ideal.Quotient.mk (span {d}) (ψ (qFactorial q n)) =
      Ideal.Quotient.mk (span {d}) (n.factorial : A) := by
  have he : Ideal.Quotient.mk (span {d}) (q ^ p) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (span {d})), Ideal.Quotient.eq,
      mem_span_singleton, hd, ← QCrys.qInteger_mul_sub_one]
    exact dvd_mul_right _ _
  rw [map_qFactorial, hq, map_qFactorial, he, qFactorial_base_one, map_natCast]

variable [NeZero p] {u : exponents p → A} (Y : Perfection A p)
  (hu : ∀ i, qFactorial q (weight i) * u i = value Y i)

include hq hd hu in
theorem coordinate_factorial (i : exponents p) :
    ∃ r z : A, r * u i = z * Y.val 0 ^ weight i ∧
      Ideal.Quotient.mk (span {d}) (ψ r) =
        Ideal.Quotient.mk (span {d}) ((weight i).factorial : A) := by
  obtain ⟨j, _, hj⟩ := exists_remainder i
  refine ⟨qFactorial q (weight i), value Y j, ?_, frobenius_qFactorial_mod hq hd _⟩
  rw [hu, ← value_fraction Y 0 (weight i), fraction_eq_nsmul, ← value_add, hj]

end TauCeti.Prismatic.Nygaard.Coordinate

universe v

namespace TauCeti.Prism.Hom.DiagonalBasis

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  {f : Hom P Q} {d : P.Orientation} {e : R} {u : exponents p → A} {c : exponents p → Rˣ}
  (b : f.DiagonalBasis d e weight u (scale p) c)
  (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

local notation "ψ" => DeltaRing.frobenius p A
local notation "δ" => d.map f
local notation "V" => twist ψ (A ⧸ Ideal.span (singleton (Orientation.gen δ)))
local notation "π" => Ideal.Quotient.mk (Ideal.span (singleton (Orientation.gen δ)))

include b hR ht in
/-- The exact cutoff in Lemma 12.7 (2), in the twisted scalar action. -/
theorem coordinate_image (n : ℕ) :
    (δ).dividedImage n = ⨅ m : ℕ, cutoff ψ (δ).gen u n ⊔
      (p : A) ^ m • (⊤ : Submodule A V) := by
  rw [← weightSpan_eq_cutoff]
  exact (goodForSteps_iff.mp (b.good hR ht)).2 n

include b hR ht

/-- A closed filtration with the indicated cyclic associated grades is good. -/
theorem coordinate_good
    (Y : Perfection A p) {q x : A}
    (hq : ψ q = q ^ p) (hd : (δ).gen = QCrys.qInteger q p)
    (hu : ∀ i, qFactorial q (weight i) * u i = value Y i) (hy : ψ (Y.val 0) = (δ).gen * x)
    (W : ℕ → Submodule A V) (hm : Monotone W)
    (hc : ∀ n, (⨅ m : ℕ, W n ⊔ (p : A) ^ m • (⊤ : Submodule A V)) ≤ W n)
    (hzero : W 0 = Submodule.span A {(show V from π 1)})
    (g : ℕ → V) (hgen : ∀ n, W (n + 1) = W n ⊔ Submodule.span A {g n})
    (hpow : ∀ n, ((n + 1).factorial : A) • g n - (show V from π (x ^ (n + 1))) ∈ W n) :
    GoodForSteps (δ).isRegular (fil ψ Q.ideal) W :=
  b.presentation.good_of_divided_powers hR ht W hm hc hy hzero g hgen hpow
    (coordinate_factorial hq hd Y hu)

/-- The entire step, including the preceding grades, has the strict cutoff. -/
theorem coordinate_step
    (Y : Perfection A p) {q x : A}
    (hq : ψ q = q ^ p) (hd : (δ).gen = QCrys.qInteger q p)
    (hu : ∀ i, qFactorial q (weight i) * u i = value Y i) (hy : ψ (Y.val 0) = (δ).gen * x)
    (W : ℕ → Submodule A V) (hm : Monotone W)
    (hc : ∀ n, (⨅ m : ℕ, W n ⊔ (p : A) ^ m • (⊤ : Submodule A V)) ≤ W n)
    (hzero : W 0 = Submodule.span A {(show V from π 1)})
    (g : ℕ → V) (hgen : ∀ n, W (n + 1) = W n ⊔ Submodule.span A {g n})
    (hpow : ∀ n, ((n + 1).factorial : A) • g n - (show V from π (x ^ (n + 1))) ∈ W n) (n : ℕ) :
    W n = ⨅ m : ℕ, cutoff ψ (δ).gen u n ⊔ (p : A) ^ m • (⊤ : Submodule A V) := by
  have h := b.coordinate_good hR ht Y hq hd hu hy W hm hc hzero g hgen hpow
  exact ((goodForSteps_iff.mp h).2 n).symm.trans (b.coordinate_image hR ht n)

end TauCeti.Prism.Hom.DiagonalBasis
