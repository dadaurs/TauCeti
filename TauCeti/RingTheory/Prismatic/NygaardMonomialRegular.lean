/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.RingTheory.AdicCompletion.Quotient
public import TauCeti.RingTheory.AdicCompletion.Regular.Pair
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Regular.Pair

/-!
# Regularity of the monomial in a completed root presentation

For a cancellative additive monoid the coefficient at j+i recovers the
coefficient at i before multiplying by X^j. This makes every monomial
regular modulo p, provided p is regular on the coefficients. Completion
gives regularity in both orders, including p-torsion-freeness and
p-adic completeness of all the quotients by powers of X^j.
-/

public section

open Ideal RingTheory.Sequence
open _root_.AddMonoidAlgebra

namespace TauCeti.Prismatic.Nygaard

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [IsCancelAdd M] {p : ℕ}
  (hp : IsRegular (p : R)) (j : M)

local notation "U" => AddMonoidAlgebra R M
local notation "I" => span {(p : U)}
local notation "C" => AdicCompletion I U
local notation "X" => of' R M j
local notation "Y" => AdicCompletion.of I U X

include hp

/-- The initial pair is weakly regular even when the monoid has units. -/
theorem weaklyRegular_natCast_monomial : IsWeaklyRegular U [(p : U), X] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨(AddMonoidAlgebra.isRegular_natCast_iff.mpr hp).left.isSMulRegular,
    isSMulRegular_quotSMulTop_iff.mpr fun m c h ↦ ?_⟩
  rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, mem_span_singleton,
    ← map_natCast (algebraMap R U), algebraMap_dvd_iff]
  intro i
  have hc := congrArg (fun x : U ↦ x.coeff (j + i)) h
  simp only [smul_eq_mul, of'_apply, coeff_single_mul_add, one_mul] at hc
  rw [← hc]
  exact algebraMap_dvd_iff.mp (by rw [map_natCast]; exact dvd_mul_right _ _) _

/-- The pair remains weakly regular in the completed monoid algebra. -/
theorem weaklyRegular_natCast_completedMonomial :
    IsWeaklyRegular C [(p : C), Y] := by
  have h := (isWeaklyRegular_map_algebraMap_iff (S := C) C [(p : U), X]).mpr
    (weaklyRegular_natCast_monomial hp j).adicCompletion_span_left
  simp only [List.map_cons, List.map_nil, map_natCast] at h
  exact h

/-- The completed monomial is regular before reduction. -/
theorem isRegular_completedMonomial : IsRegular Y := by
  have h := (weaklyRegular_natCast_monomial hp j).adicCompletion_span_left_swap
  rw [isWeaklyRegular_cons_iff] at h
  rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff]
  change IsSMulRegular C (algebraMap U C X)
  rw [isSMulRegular_algebraMap_iff]
  exact h.1

/-- Every thickening of the monomial quotient is p-torsion-free. -/
theorem isRegular_natCast_quotient_completedMonomial_pow (n : ℕ) :
    IsRegular (p : C ⧸ span {Y ^ n}) := by
  have h := (weaklyRegular_natCast_completedMonomial hp j).isSMulRegular_mk_quotient_span_pow n
  rw [map_natCast] at h
  exact isLeftRegular_iff_isRegular.mp h

/-- The ordinary quotient by a power of the monomial is already complete. -/
theorem isAdicComplete_quotient_completedMonomial_pow (n : ℕ) :
    IsAdicComplete (span {(p : C ⧸ span {Y ^ n})}) (C ⧸ span {Y ^ n}) := by
  have : IsAdicComplete (span {(p : C)}) C := by
    have h := AdicCompletion.isAdicComplete_self I (Submodule.fg_span_singleton _)
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h
  simpa only [map_natCast] using
    (weaklyRegular_natCast_completedMonomial hp j).isAdicComplete_quotient_span_pow n

end TauCeti.Prismatic.Nygaard
