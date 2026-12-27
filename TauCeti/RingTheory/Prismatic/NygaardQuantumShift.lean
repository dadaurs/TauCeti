/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumSpan

-- Integral translation of exponents is addition of rationals.
import all TauCeti.RingTheory.Prismatic.NygaardRootExponents
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateWeights

/-!
# Translation by integral divided powers

Multiplying the block of weight zero by the `n`th divided power
translates its basis to the block of weight `n`, with the diagonal
unit factors included.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prismatic.Nygaard.Coordinate

theorem weight_add_integer {p : ℕ} [NeZero p] (i : exponents p) (n : ℕ) :
    weight (i + fraction p 0 n) = weight i + n := by
  change ⌊(i : ℚ) + (n : ℚ) / (p : ℚ) ^ 0⌋₊ = _
  rw [pow_zero, div_one, Nat.floor_add_natCast (nonneg i)]
  rfl

end TauCeti.Prismatic.Nygaard.Coordinate

universe v

namespace TauCeti.Prism.Hom.QuantumBasis

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  {f : Hom P Q} {d : P.Orientation} {q : R} {Y : Perfection A p} {u : exponents p → A}
  (b : f.QuantumBasis d q Y u) (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

local notation "δ" => d.map f
local notation "ψ" => DeltaRing.frobenius p A
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "π" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))

variable {x : A} (hx : Y.val 0 ^ p = (d.map f).gen * x)
  {e : R} {U : exponents p → A} (a : f.WeightPresentation d e weight u U)

include a in
theorem dividedPower_shift (i : exponents p) (hi : weight i = 0) (n : ℕ) :
    π (U i) * b.dividedPower ht hx n = π (U (i + fraction p 0 n)) := by
  have hw := weight_add_integer i n
  rw [hi, zero_add] at hw
  have hu := b.monomial (i + fraction p 0 n)
  rw [hw, value_add, value_fraction] at hu
  have hu' := b.monomial i
  rw [hi, qFactorial_zero, one_mul] at hu'
  rw [← hu'] at hu
  have ha := a.diagonal (i + fraction p 0 n)
  rw [hw] at ha
  have hq : ψ (f q) = f q ^ p := by rw [← f.map_frobenius, b.parameter, map_pow]
  have hd : (δ).gen = QCrys.qInteger (f q) p := by
    change f d.gen = _
    rw [b.orientation, QCrys.map_qInteger]
  have he := power_divided_relation (δ).isRegular ((frobenius_roots ht Y 0).trans hx)
    ha hu (frobenius_qFactorial_mod hq hd n)
  have hi' := a.diagonal i
  rw [hi, pow_zero, one_mul] at hi'
  change π (ψ (n.factorial : A)) * π _ = π (ψ (u i)) * π (x ^ n) at he
  rw [map_natCast, map_natCast, ← hi'] at he
  apply regular_natCast ht (δ) (Nat.factorial_ne_zero n)
  change (_ : L) * (_ * _) = (_ : L) * _
  rw [mul_left_comm, b.factorial_mul_dividedPower, he]

end TauCeti.Prism.Hom.QuantumBasis
