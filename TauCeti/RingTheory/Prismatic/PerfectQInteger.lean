/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.Prismatic.PerfectLift

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.ModPrime
import TauCeti.RingTheory.DeltaRing.Torsion

/-!
# The q-integer dichotomy for perfect prism domains

In a perfect p-complete δ-domain the reduction modulo p is a domain.
Thus the q-integer `[p]q` is regular modulo p unless it vanishes there.
When Frobenius acts on q by the p-th power, vanishing forces q to be one.
This gives the crystalline and transversal cases for the coefficient
rings of the one-variable q-divided Nygaard model.
-/

public section

namespace TauCeti

open DeltaRing Ideal QCrys

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]

omit hp in
/-- If the q-integer is divisible by p, then q is one. Iterating inverse
Frobenius forces q minus one to be divisible by all powers of p. -/
theorem QCrys.eq_one_of_dvd_qInteger [IsHausdorff (span {(p : A)}) A]
    {φ : A ≃+* A} {q : A} (hq : φ q = q ^ p) (hd : (p : A) ∣ qInteger q p) :
    q = 1 := by
  apply sub_eq_zero.mp
  apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : A)
  intro n
  induction n with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have h := map_dvd φ.symm (mul_dvd_mul hd ih)
    rwa [← pow_succ', qInteger_mul_sub_one, ← hq, map_pow, map_natCast,
      map_sub, RingEquiv.symm_apply_apply, map_one] at h

variable [DeltaRing p A] [IsDomain A] (hA : IsPerfect p A)

include hA in
/-- Teichmüller representatives in the Witt presentation detect zero divisors. -/
theorem DeltaRing.IsPerfect.isDomain_quotient_natCast [IsAdicComplete (span {(p : A)}) A] :
    IsDomain (A ⧸ span {(p : A)}) := by
  let k := A ⧸ span {(p : A)}
  have : CharP k p := IsHausdorff.charP_quotient_span_natCast (p := p) (A := A) inferInstance
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  obtain ⟨e, -, -⟩ := hA.exists_ringEquiv_wittVector
  have : IsDomain (WittVector p k) := e.toMulEquiv.isDomain_iff.mp inferInstance
  have hz (x : k) (h : WittVector.teichmuller p x = 0) : x = 0 := by
    simpa using congrArg (fun y : WittVector p k ↦ y.coeff 0) h
  have : NoZeroDivisors k := by
    constructor
    intro x y hxy
    have h : WittVector.teichmuller p x * WittVector.teichmuller p y = 0 := by
      rw [← map_mul, hxy, WittVector.teichmuller_zero]
    exact (mul_eq_zero.mp h).imp (hz x) (hz y)
  exact NoZeroDivisors.to_isDomain k

include hA in
/-- A p-adically separated perfect δ-domain has characteristic zero. -/
theorem DeltaRing.IsPerfect.charZero_of_isDomain [IsHausdorff (span {(p : A)}) A] :
    CharZero A := by
  have := IsHausdorff.charP_quotient_span_natCast (p := p) (A := A) inferInstance
  refine (CharZero.charZero_iff_forall_prime_ne_zero _).mpr fun l hl he ↦ ?_
  have h : (l : A ⧸ span {(p : A)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), he, map_zero]
  have e := ((Nat.dvd_prime hl).mp ((CharP.cast_eq_zero_iff _ p l).mp h)).resolve_left hp.out.ne_one
  exact hA.isRegular_natCast.ne_zero (e.symm ▸ he)

include hA in
/-- The dichotomy for the q-divided model over a perfect coefficient prism. -/
theorem Prism.eq_one_or_isLeftRegular_qInteger (P : Prism p A) {q : A}
    (hq : DeltaRing.frobenius p A q = q ^ p) :
    q = 1 ∨ IsLeftRegular (Ideal.Quotient.mk (span {(p : A)}) (qInteger q p)) := by
  have := P.isAdicComplete_natCast_of_isPerfect hA
  have := hA.isDomain_quotient_natCast
  by_cases hd : (p : A) ∣ qInteger q p
  · exact Or.inl (eq_one_of_dvd_qInteger ((hA.frobeniusEquiv_apply q).trans hq) hd)
  · right
    refine (isRegular_iff_ne_zero.mpr ?_).left
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]

end TauCeti
