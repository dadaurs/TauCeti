/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardMonoidCoordinates
public import TauCeti.RingTheory.Prismatic.NygaardRegularCompletion
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Completed coordinate quotients of monoid algebras

The monomial calculation on the special fibre gives the source regularity
in the derived completed quotient comparison. We also record the resulting
absence of `p`-torsion on the quotient. This is the ring-level coordinate
base change in the torsion-free setting of Bhatt–Scholze, Proposition 12.8.
-/

public noncomputable section

open CategoryTheory DerivedCategory RingTheory.Sequence Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {ι E R : Type*} [DecidableEq ι] [AddCancelCommMonoid E] [CommRing R] (p : ℕ)

/-- Reduce all coefficients. -/
abbrev reduce (R M : Type*) [CommRing R] [AddCommMonoid M] :=
  AddMonoidAlgebra.mapRingHom M (Ideal.Quotient.mk (span {(p : R)}))

theorem reduce_surjective (R M : Type*) [CommRing R] [AddCommMonoid M] :
    Function.Surjective (reduce p R M) := by
  intro x
  rw [← RingHom.mem_rangeS, reduce, AddMonoidAlgebra.mem_rangeS_mapRingHom_iff]
  exact fun _ ↦ Ideal.Quotient.mk_surjective _

theorem ker_reduce (R M : Type*) [CommRing R] [AddCommMonoid M] :
    RingHom.ker (reduce p R M) = span {(p : AddMonoidAlgebra R M)} := by
  rw [reduce, AddMonoidAlgebra.ker_mapRingHom, Ideal.mk_ker, Ideal.map_span,
    Set.image_singleton, map_natCast]

theorem reduce_variableAt (t : E) (i : ι) :
    reduce p R (ι → E) (variableAt R t i) = variableAt (R ⧸ span {(p : R)}) t i := by
  change AddMonoidAlgebra.mapRingHom _ _ (AddMonoidAlgebra.single _ _) =
    AddMonoidAlgebra.single _ _
  simp

local notation "P" => AddMonoidAlgebra R (ι → E)

/-- Weak regularity modulo `p`, even with torsion in the coefficients. -/
theorem weaklyRegular_mod (t : E) (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular (QuotSMulTop (p : P) P) (l.map (variableAt R t)) := by
  rw [weaklyRegular_mod_iff_map _ _ _ (reduce_surjective p R (ι → E)) (ker_reduce p R _)]
  simpa only [List.map_map, Function.comp_def, reduce_variableAt] using
    (weaklyRegular (R := R ⧸ span {(p : R)}) t l hl)

omit [DecidableEq ι] in
theorem regular_p (hp : IsSMulRegular R (p : R)) :
    IsSMulRegular P (p : P) := by
  have h : _root_.IsRegular (p : R) := isLeftRegular_iff_isRegular.mp hp
  have h' : _root_.IsRegular (p : P) := by simpa using h
  exact h'.left.isSMulRegular

/-- The completed coefficient ring with the given coordinate exponents. -/
abbrev completed (R ι E : Type*) [CommRing R] [AddCancelCommMonoid E] :=
  AdicCompletion (span {(p : AddMonoidAlgebra R (ι → E))}) (AddMonoidAlgebra R (ι → E))

/-- The coordinate functions in the completed ring. -/
abbrev coord (R : Type*) [CommRing R] (t : E) (i : ι) :=
  algebraMap (AddMonoidAlgebra R (ι → E)) (completed p R ι E) (variableAt R t i)

local notation "C" => completed p R ι E

theorem coordinate_sequence (hp : IsSMulRegular R (p : R)) (t : E)
    (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular C (l.map (coord p R t) ++ [(p : C)]) := by
  have h := (isSMulRegular_algebraMap_iff C).mpr
    (regular_p (ι := ι) (E := E) p hp).adicCompletion
  have h' := regular_sequence_of_regular_mod IsDerivedComplete.of_isAdicComplete h _
    ((weaklyRegular_mod_completion_iff _ _).mpr (weaklyRegular_mod p (R := R) t l hl))
  rw [List.map_map, map_natCast] at h'
  exact h'

/-- Quotienting by the coordinates preserves absence of `p`-torsion. -/
theorem regular_p_quotient (hp : IsSMulRegular R (p : R)) (t : E)
    (l : List ι) (hl : l.Nodup) :
    IsSMulRegular (C ⧸ ofList (l.map (coord p R t))) (p : C) := by
  have h := ((isWeaklyRegular_append_iff C _ _).mp (coordinate_sequence p hp t l hl)).2
  rw [isWeaklyRegular_singleton_iff, Ideal.smul_eq_mul, Ideal.mul_top] at h
  exact h

section Evaluation

variable {S T : Type u} [CommRing S] [CommRing T] {σ Γ : Type} [DecidableEq σ]
  [AddCancelCommMonoid Γ] [IsAdicComplete (span {(p : T)}) T]
  [HasDerivedCategory.{w} (ModuleCat.{u} (completed p S σ Γ))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} T)]

/-- Derived `p`-completed evaluation of a coordinate quotient. Only the
target regularity of the chosen coordinate values needs to be supplied. -/
def quotientIso (g : AddMonoidAlgebra S (σ → Γ) →+* T)
    (hp : IsSMulRegular S (p : S)) (ht : IsSMulRegular T (p : T))
    (t : Γ) (l : List σ) (hl : l.Nodup)
    (hy : IsWeaklyRegular (QuotSMulTop (p : T) T) (l.map (g ∘ variableAt S t))) :
    (transport (derivedCompletedBaseChange (span {(p : T)}) (Submodule.fg_span_singleton _)
      (completedEvaluation p g))).obj (.of (completed p S σ Γ)
        (completed p S σ Γ ⧸ ofList (l.map (coord p S t)))) ≅
          (singleFunctor _ 0).obj (.of T (T ⧸ ofList (l.map (g ∘ variableAt S t)))) := by
  have e := completedEvaluationQuotientIso p g _ (regular_p p hp) ht
    (weaklyRegular_mod p t l hl) (by rw [List.map_map]; exact hy)
  rw [List.map_map, List.map_map] at e
  exact e

end Evaluation

end TauCeti.Prismatic.Nygaard.Coordinate
