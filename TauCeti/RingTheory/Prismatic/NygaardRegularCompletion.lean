/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRegularReduction
public import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Weakly regular coordinates on special fibres of completions

We transport the special fibre regularity hypothesis of the coordinate
calculation to a principal adic completion, and express it in terms of
any presentation of the special fibre by a surjective ring homomorphism.
-/

public noncomputable section

open CategoryTheory DerivedCategory RingTheory.Sequence Ideal AdicCompletion
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type*} [CommRing A] [CommRing B] (r : A) (rs : List A)

/-- The principal module quotient of a ring is the corresponding ring
quotient as a module over the ring. -/
def modEquiv (r : A) : QuotSMulTop r A ≃ₗ[A] A ⧸ span {r} :=
  Submodule.quotEquivOfEq _ _ (by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])

/-- Check regularity modulo a parameter using any quotient presentation. -/
theorem weaklyRegular_mod_iff_map (g : A →+* B) (hg : Function.Surjective g)
    (hk : RingHom.ker g = span {r}) :
    IsWeaklyRegular (QuotSMulTop r A) rs ↔ IsWeaklyRegular B (rs.map g) := by
  let e := ((modEquiv r).trans (Submodule.quotEquivOfEq _ _ hk.symm)).toAddEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hg).toAddEquiv
  refine e.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr ?_)
  refine List.forall₂_same.mpr fun a _ x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    change g (a * x) = g a * g x
    exact map_mul _ _ _

local notation "C" => AdicCompletion (span (singleton r)) A

/-- Regularity on the special fibre can be checked before completion. -/
theorem weaklyRegular_mod_completion_iff :
    IsWeaklyRegular (QuotSMulTop (algebraMap A C r) C) (rs.map (algebraMap A C)) ↔
      IsWeaklyRegular (QuotSMulTop r A) rs := by
  have e := quotientMapPowAlgEquiv (Submodule.fg_span_singleton r) 1
  rw [pow_one] at e
  have he : (span {r}).map (algebraMap A C) = span {algebraMap A C r} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [he] at e
  rw [(modEquiv _).isWeaklyRegular_congr, (modEquiv r).isWeaklyRegular_congr,
    isWeaklyRegular_map_algebraMap_iff C]
  exact e.toLinearEquiv.isWeaklyRegular_congr rs

/-- Lift a sequence regular on the special fibre to the completed ring. -/
theorem weaklyRegular_completion (hr : IsSMulRegular A r)
    (hx : IsWeaklyRegular (QuotSMulTop r A) rs) :
    IsWeaklyRegular C (rs.map (algebraMap A C)) := by
  have hp := (isSMulRegular_algebraMap_iff C).mpr hr.adicCompletion
  have h := regular_sequence_of_regular_mod IsDerivedComplete.of_isAdicComplete hp _
    ((weaklyRegular_mod_completion_iff r rs).mpr hx)
  exact ((isWeaklyRegular_append_iff C _ _).mp h).1

section Comparison

variable {R T : Type u} [CommRing R] [CommRing T] (p : ℕ)
  [IsAdicComplete (span {(p : T)}) T] (g : R →+* T)

local notation "D" => AdicCompletion (span (singleton (p : R))) R

/-- Extend the evaluation homomorphism to the completed source. -/
abbrev completedEvaluation : D →+* T :=
  liftOfComplete (J := span {(p : T)}) g (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

variable [HasDerivedCategory.{w} (ModuleCat.{u} (AdicCompletion (span {(p : R)}) R))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} T)]

/-- Derived completed base change of a coordinate quotient from the completed
source to a complete target. Only the algebraic special fibres occur in the
regularity hypotheses. -/
def completedEvaluationQuotientIso (xs : List R) (hp : IsSMulRegular R (p : R))
    (ht : IsSMulRegular T (p : T)) (hx : IsWeaklyRegular (QuotSMulTop (p : R) R) xs)
    (hy : IsWeaklyRegular (QuotSMulTop (p : T) T) (xs.map g)) :
    (transport (derivedCompletedBaseChange (span {(p : T)}) (Submodule.fg_span_singleton _)
      (completedEvaluation p g))).obj (.of D (D ⧸ ofList (xs.map (algebraMap R D)))) ≅
        (singleFunctor _ 0).obj (.of T (T ⧸ ofList (xs.map g))) := by
  have h := weaklyRegular_completion (p : R) xs hp hx
  have he : (xs.map (algebraMap R D)).map (completedEvaluation p g) = xs.map g := by
    simp [List.map_map, Function.comp_def, completedEvaluation]
  have h' := regular_sequence_of_regular_mod IsDerivedComplete.of_isAdicComplete ht _ hy
  have h'' := ((isWeaklyRegular_append_iff T _ _).mp h').1
  rw [← he] at h'' ⊢
  exact completedRegularQuotientIso _ _ IsDerivedComplete.of_isAdicComplete _ h h''

end Comparison

end TauCeti.Prismatic.Nygaard
