/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFactorialSplit

/-!
# Regularity of the quantum factorial in a transversal prism

The orientation is regular modulo `p`. The same is true of its
Frobenius iterates, and the factorization at multiples of `p` reduces
regularity of the quantum factorial to that of a smaller factorial.
Derived completeness lifts the result from the special fibre.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [DeltaRing p R]
  {P : Prism p R} (d : P.Orientation) (ht : P.IsTransversal) {q : R}
  (hq : DeltaRing.frobenius p R q = q ^ p) (hd : d.gen = QCrys.qInteger q p)

local notation "φ" => DeltaRing.frobenius p R
local notation "V" => QuotSMulTop (p : R) R

theorem regular_mod_frobenius {x : R} (h : IsSMulRegular V x) : IsSMulRegular V (φ x) := by
  obtain ⟨b, hb⟩ := (DeltaRing.isFrobeniusLift_frobenius p R).dvd_sub_pow x
  have he (z : V) : (φ x) • z = x ^ p • z := by
    rw [← sub_eq_zero, ← sub_smul, hb, mul_smul]
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (b • z)
    rw [← hy, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Submodule.mem_top, rfl⟩
  intro a b hab
  exact (IsSMulRegular.pow p h) ((he a).symm.trans (hab.trans (he b)))

include ht in
theorem regular_orientation_mod : IsSMulRegular V d.gen := by
  have hp : IsSMulRegular (QuotSMulTop d.gen R) (p : R) := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    rintro x ⟨y, _, hy⟩
    obtain ⟨z, hz⟩ := d.dvd_of_transversal ht x ⟨y, hy.symm⟩
    exact ⟨z, Submodule.mem_top, hz.symm⟩
  exact regular_mod_of_regular_mod (X := R) (show IsSMulRegular R d.gen from d.isRegular.left) hp

include ht hq hd in
theorem regular_qFactorial_mod (n : ℕ) : IsSMulRegular V (qFactorial q n) := by
  have hd' := regular_orientation_mod d ht
  rw [hd] at hd'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, qFactorial_zero]
      exact IsSMulRegular.one _
    obtain ⟨u, hu⟩ := split_qFactorial hq (isUnit_qInteger_of_not_dvd P d hq hd) n
    rw [hu]
    have hl := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Fact.out : p.Prime).one_lt
    exact (IsSMulRegular.pow _ hd').mul
      ((regular_mod_frobenius (ih _ hl)).mul (IsUnit.isSMulRegular _ u.isUnit))

include ht hq hd in
/-- The denominator in the Frobenius calculation may be cancelled
without a flatness hypothesis on the coordinate algebra. -/
theorem regular_frobenius_qFactorial (n : ℕ) : IsRegular (φ (qFactorial q n)) := by
  apply isLeftRegular_iff_isRegular.mp
  exact regular_of_regular_mod (X := R) (P.isDerivedComplete.of_le le_sup_left)
    ht.isLeftRegular_natCast (regular_mod_frobenius (regular_qFactorial_mod d ht hq hd n))

end TauCeti.Prismatic.Nygaard.Coordinate
