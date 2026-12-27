/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Changing coefficients in a completed monomial quotient

The root presentations used for the first Nygaard quotient are
p-adically completed monoid algebras modulo a single monomial.
A coefficient equivalence extends to this presentation, acting on
coefficients as prescribed and fixing every monomial. No completeness
assumption on the coefficients or regularity of the monomial is needed.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

namespace TauCeti.Prismatic.Nygaard

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ)
  {M : Type*} [AddCommMonoid M] (e : R ≃+* S)

local notation "U" => AddMonoidAlgebra R M
local notation "V" => AddMonoidAlgebra S M
local notation "I" => span {(p : U)}
local notation "J" => span {(p : V)}
local notation "C" => AdicCompletion I U
local notation "D" => AdicCompletion J V
local notation "X" => fun i ↦ AdicCompletion.of I U (of' R M i)
local notation "Y" => fun i ↦ AdicCompletion.of J V (of' S M i)

/-- Transport of a completed monoid algebra along a coefficient equivalence. -/
def completedMonoidCongr : C ≃+* D :=
  (AdicCompletion.congrₐ (mapRingEquiv M e).toIntAlgEquiv (by
    rw [Ideal.map_span, Set.image_singleton, map_natCast])).toRingEquiv

theorem completedMonoidCongr_of (x : U) :
    completedMonoidCongr p e (AdicCompletion.of I U x) =
      AdicCompletion.of J V (mapRingEquiv M e x) := by
  unfold completedMonoidCongr
  exact AdicCompletion.congrₐ_of (mapRingEquiv M e).toIntAlgEquiv _ x

@[simp]
theorem completedMonoidCongr_monomial (i : M) :
    completedMonoidCongr p e ((X) i) = (Y) i := by
  simp only [completedMonoidCongr_of, of'_apply, mapRingEquiv_single, map_one]

@[simp]
theorem completedMonoidCongr_scalar (a : R) :
    completedMonoidCongr p e (algebraMap R C a) = algebraMap S D (e a) := by
  rw [IsScalarTower.algebraMap_apply R U C, IsScalarTower.algebraMap_apply S V D]
  change completedMonoidCongr p e (AdicCompletion.of I U (single 0 a)) =
    AdicCompletion.of J V (single 0 (e a))
  rw [completedMonoidCongr_of, mapRingEquiv_single]

variable (j : M)

local notation "P" => span {(X) j}
local notation "Q" => span {(Y) j}
local notation "π" => Ideal.Quotient.mk P
local notation "ρ" => Ideal.Quotient.mk Q

/-- The induced isomorphism after killing a chosen monomial. -/
def completedMonomialQuotientCongr : C ⧸ P ≃+* D ⧸ Q :=
  Ideal.quotientEquiv P Q (completedMonoidCongr p e) (by
    rw [Ideal.map_span, Set.image_singleton]
    change span {(Y) j} = span {completedMonoidCongr p e ((X) j)}
    rw [completedMonoidCongr_monomial])

@[simp]
theorem completedMonomialQuotientCongr_monomial (i : M) :
    completedMonomialQuotientCongr p e j (π ((X) i)) = ρ ((Y) i) := by
  rw [completedMonomialQuotientCongr, Ideal.quotientEquiv_mk, completedMonoidCongr_monomial]

@[simp]
theorem completedMonomialQuotientCongr_scalar (a : R) :
    completedMonomialQuotientCongr p e j (algebraMap R (C ⧸ P) a) =
      algebraMap S (D ⧸ Q) (e a) := by
  rw [IsScalarTower.algebraMap_apply R C (C ⧸ P), IsScalarTower.algebraMap_apply S D (D ⧸ Q)]
  change completedMonomialQuotientCongr p e j (π (algebraMap R C a)) = ρ (algebraMap S D (e a))
  rw [completedMonomialQuotientCongr, Ideal.quotientEquiv_mk, completedMonoidCongr_scalar]

end TauCeti.Prismatic.Nygaard
