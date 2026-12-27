/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicDilationContraction
import Mathlib.RingTheory.Int.Basic

/-!
# The completed toric Frobenius comparison

For I-adically complete coefficients with p and q − 1 in I, the integral
substitution of p-th powers identifies the logarithmic complex for q^p
with décalage by the q-integer of p, provided this q-integer acts regularly.
-/

public noncomputable section

namespace TauCeti.QTorus

open QCrys CategoryTheory

variable {R : Type*} [CommRing R] {I : Ideal R}

private theorem quotient_laurentQInteger {q : Rˣ} (h : (q : R) - 1 ∈ I) (a : ℤ) :
    Ideal.Quotient.mk I (laurentQInteger q a) = (a : R ⧸ I) := by
  have he (z : ℤ) : Ideal.Quotient.mk I (↑(q ^ z) : R) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      ← sub_one_mul_laurentQInteger, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right _ h
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih => rw [laurentQInteger_succ, map_add, ih, he, Int.cast_add, Int.cast_one]
  | pred i ih =>
    have e := congrArg (Ideal.Quotient.mk I) (laurentQInteger_succ q (-(i : ℤ) - 1))
    rw [sub_add_cancel, ih, map_add, he] at e
    rw [Int.cast_sub, Int.cast_one]
    exact eq_sub_of_add_eq e.symm

variable [IsAdicComplete I R] {p : ℕ} [Fact p.Prime] {q : Rˣ}
  (hp : (p : R) ∈ I) (hq : (q : R) - 1 ∈ I)

include hp hq

theorem isUnit_laurentQInteger_of_not_dvd {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    IsUnit (laurentQInteger q a) := by
  have hpr : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))
  have hc := (hpr.irreducible.coprime_iff_not_dvd.mpr ha).map (Int.castRingHom (R ⧸ I))
  have hz : (p : R ⧸ I) = 0 := by
    simpa using (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hp
  apply (isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)).map_nonunit
  rw [quotient_laurentQInteger hq]
  simpa [hz, isCoprime_zero_left] using hc

theorem quasiIso_adicDilationMap (ι : Type*) [Finite ι] [LinearOrder ι]
    (ha : IsSMulRegular R (laurentQInteger q (p : ℤ))) :
    QuasiIso (adicDilationMap I q p ι ha (Fact.out : p.Prime).ne_zero) :=
  quasiIso_adicDilationMap_of_dvd I q p ι _ ha
    (fun _ hn ↦ (isUnit_laurentQInteger_of_not_dvd hp hq hn).dvd)

end TauCeti.QTorus
