/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.DividedRootSymbols

/-!
# Divided powers on the p-spaced blocks of the reduction

Modulo the initial q-integer, the prime-to-p factors of the q-factorial
repeat with period p. Thus the reduced divided Frobenius of the n-th
symbol is the normalized power of index `n*p` times the n-th power of
one fixed unit. This identifies the block normalization of the divided
power map without a torsion hypothesis on the target.
-/

public noncomputable section

namespace TauCeti

namespace QCrys

variable {A : Type*} [CommRing A] {p : ℕ} {q : A}

/-- A vanishing q-integer gives a period for the complete sequence of q-integers. -/
theorem qInteger_add_of_eq_zero (h : qInteger q p = 0) (n : ℕ) :
    qInteger q (p + n) = qInteger q n := by
  have he : q ^ p = 1 := sub_eq_zero.mp (by rw [← qInteger_mul_sub_one, h, zero_mul])
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [← Nat.add_assoc, qInteger_succ, qInteger_succ, ih, pow_add, he, one_mul]

/-- Under the same hypothesis the product outside the multiples of p
is exactly a power of one block. -/
theorem qFactorialAway_mul_of_eq_zero (h : qInteger q p = 0) (n : ℕ) :
    qFactorialAway q p (n * p) = qFactorialAway q p p ^ n := by
  induction n with
  | zero => simp [qFactorialAway]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm, pow_succ', ← ih]
    unfold qFactorialAway
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Nat.add_assoc, qInteger_add_of_eq_zero h, Nat.dvd_add_right (dvd_refl p)]

end QCrys

namespace DeltaRing.RootDatum

open QCrys Ideal Prismatic.Nygaard DividedPowerAlgebra

variable {p : ℕ} [hp : Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] {q : D}
  (t : RootDatum p D) (hd : t.d = qInteger q p) (hq : delta p q = 0)
  (hc : t.c = 0) (hr : IsRegular t.d)

local notation "φ" => frobenius p D
local notation "J" => span {(t.d : D)}
local notation "π" => Ideal.Quotient.mk J
local notation "b" => t.qDividedPower q
local notation "σ" => t.qSymbol hd (frobenius_apply_of_delta_eq_zero hq) hc
local notation "G" => grDividedFrobenius φ hr
local notation "u" => π (qFactorialAway q p p)

/-- The factor between normalized blocks and symbols is a geometric progression. -/
theorem grDividedFrobenius_qSymbol_eq_pow_mul (n : ℕ) :
    G n (σ n) = u ^ n * π (b (n * p)) := by
  have hz : qInteger (π q) p = 0 := by
    rw [← map_qInteger, ← hd, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  rw [grDividedFrobenius_qSymbol, map_mul, map_qFactorialAway, map_qFactorialAway,
    qFactorialAway_mul_of_eq_zero hz]

include hd hq hc hr in
/-- The reductions of the normalized powers with index divisible by p
satisfy the ordinary divided power multiplication law. -/
theorem mk_qDividedPower_mul_block (m n : ℕ) :
    π (b (m * p)) * π (b (n * p)) = (m + n).choose m • π (b ((m + n) * p)) := by
  have hu : IsUnit (u) :=
    (isUnit_qFactorialAway t.natCast_mem_jacobson (hd ▸ t.mem_jacobson) p).map π
  have h := t.grDividedFrobenius_qSymbol_mul hd hq hc hr m n
  rw [t.grDividedFrobenius_qSymbol_eq_pow_mul hd hq hc hr,
    t.grDividedFrobenius_qSymbol_eq_pow_mul hd hq hc hr,
    t.grDividedFrobenius_qSymbol_eq_pow_mul hd hq hc hr, mul_mul_mul_comm,
    ← pow_add, ← mul_smul_comm] at h
  exact (hu.pow (m + n)).isRegular.left h

/-- The ordinary divided power map in block coordinates. -/
def qBlockHom (R : Type*) [CommRing R] [Algebra R (D ⧸ J)] :
    DividedPowerAlgebra R R →ₐ[R] (D ⧸ J) :=
  liftRankOne (R := R) (A := D ⧸ J) (fun n ↦ π (b (n * p))) (by
    have h := t.qFactorial_mul_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) 0
    rw [qFactorial_zero, one_mul, pow_zero] at h
    rw [zero_mul, h, map_one]) (t.mk_qDividedPower_mul_block hd hq hc hr)

/-- Each basis element maps to its p-spaced normalized power. -/
@[simp]
theorem qBlockHom_dp (R : Type*) [CommRing R] [Algebra R (D ⧸ J)] (n : ℕ) :
    t.qBlockHom hd hq hc hr R (dp R n (1 : R)) = π (b (n * p)) :=
  liftRankOne_dp_at_one _ _ _ _

/-- Comparison between the symbol and block conventions in every degree. -/
theorem qSymbolHom_eq_pow_mul_qBlockHom (R : Type*) [CommRing R] [Algebra R (D ⧸ J)] (n : ℕ) :
    t.qSymbolHom hd hq hc hr R (dp R n (1 : R)) =
      u ^ n * t.qBlockHom hd hq hc hr R (dp R n (1 : R)) := by
  rw [qSymbolHom_dp, qBlockHom_dp, t.grDividedFrobenius_qSymbol_eq_pow_mul hd hq hc hr]

end DeltaRing.RootDatum

end TauCeti
