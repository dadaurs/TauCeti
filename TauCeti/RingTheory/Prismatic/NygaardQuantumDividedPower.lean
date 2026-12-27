/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumQuotientIso
import TauCeti.RingTheory.Jacobson.Basic

-- Compute the weight at integral exponents.
import all TauCeti.RingTheory.Prismatic.NygaardRootExponents
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateWeights

/-!
# Integral divided powers of the degree-one coordinate

For every integer index the quantum monomial equation yields an
ordinary divided power in the reduction. Transversality makes this
element unique, independently of any choice of basis.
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
local notation "ψ" => DeltaRing.frobenius p A
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "π" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))

include ht in
theorem regular_natCast (o : Q.Orientation) {n : ℕ} (hn : n ≠ 0) :
    IsLeftRegular (n : A ⧸ span {o.gen}) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : p ∣ n
    · obtain ⟨k, rfl⟩ := he
      have hk := right_ne_zero_of_mul hn
      have hl := ih k (by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
          (Fact.out : p.Prime).one_lt (Nat.pos_of_ne_zero hk)) hk
      rw [Nat.cast_mul]
      exact (regular_reduction ht o).mul hl
    · have hu := Ring.isUnit_natCast_of_coprime_of_mem_jacobson Q.natCast_mem_jacobson
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr he)
      have hv := hu.map (Ideal.Quotient.mk (span {o.gen}))
      rw [map_natCast] at hv
      exact hv.isRegular.left

variable {x : A} (hx : Y.val 0 ^ p = (d.map f).gen * x)

include b ht hx in
theorem existsUnique_divided_power (n : ℕ) :
    ∃! z : L, (n.factorial : L) * z = π (x ^ n) := by
  have hw : weight (fraction p 0 n) = n := by
    change ⌊((n : ℚ) / (p : ℚ) ^ 0)⌋₊ = n
    simp
  have hu := b.monomial (fraction p 0 n)
  rw [hw, value_fraction] at hu
  obtain ⟨c, hc⟩ :=
    f.frobenius_coordinate d ht b.parameter b.orientation Y b.monomial (fraction p 0 n)
  rw [hw] at hc
  have hq : ψ (f q) = f q ^ p := by rw [← f.map_frobenius, b.parameter, map_pow]
  have hd : (δ).gen = QCrys.qInteger (f q) p := by
    change f d.gen = _
    rw [b.orientation, QCrys.map_qInteger]
  have he := power_divided_relation (δ).isRegular ((frobenius_roots ht Y 0).trans hx)
    hc.symm (hu.trans (one_mul _).symm) (frobenius_qFactorial_mod hq hd n)
  rw [one_smul] at he
  change π (ψ (n.factorial : A)) * π _ = π (x ^ n) at he
  rw [map_natCast, map_natCast] at he
  exact ⟨_, he, fun y hy ↦ regular_natCast ht (δ) (Nat.factorial_ne_zero n) (hy.trans he.symm)⟩

/-- The integral divided power of the reduction of the divided variable. -/
def dividedPower (n : ℕ) : L := (b.existsUnique_divided_power ht hx n).choose

theorem factorial_mul_dividedPower (n : ℕ) :
    (n.factorial : L) * b.dividedPower ht hx n = π (x ^ n) :=
  (b.existsUnique_divided_power ht hx n).choose_spec.1

theorem dividedPower_zero : b.dividedPower ht hx 0 = 1 := by
  simpa using b.factorial_mul_dividedPower ht hx 0

theorem dividedPower_one : b.dividedPower ht hx 1 = π x := by
  simpa using b.factorial_mul_dividedPower ht hx 1

theorem dividedPower_mul (m n : ℕ) :
    b.dividedPower ht hx m * b.dividedPower ht hx n =
      ((m + n).choose n : L) * b.dividedPower ht hx (m + n) := by
  have h := congrArg (Nat.cast : ℕ → L) (Nat.add_choose_mul_factorial_mul_factorial m n)
  simp only [Nat.cast_mul] at h
  apply (regular_natCast ht (δ) (Nat.factorial_ne_zero m)).mul
    (regular_natCast ht (δ) (Nat.factorial_ne_zero n))
  change (_ * _) * (_ * _) = (_ * _) * (_ * _)
  rw [mul_mul_mul_comm, b.factorial_mul_dividedPower, b.factorial_mul_dividedPower,
    ← map_mul, ← pow_add, ← b.factorial_mul_dividedPower ht hx (m + n), ← h]
  ac_rfl

end TauCeti.Prism.Hom.QuantumBasis
