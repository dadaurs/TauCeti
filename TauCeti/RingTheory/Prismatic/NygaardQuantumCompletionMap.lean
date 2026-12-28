/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumEvaluation
public import TauCeti.RingTheory.Prismatic.NygaardRegularCompletion
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Coefficient changes on the completed coordinate quotient

A homomorphism on coefficients induces a homomorphism of the
polynomial algebras modulo the original variable and then a map of
their completions. Composition holds on the nose as a ring map.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

universe u

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable (p : ℕ) [NeZero p] {K L M : Type u} [CommRing K] [CommRing L] [CommRing M]
  (σ : K →+* L) (τ : L →+* M)

local notation:max "T" k:max => AddMonoidAlgebra k (exponents p)
local notation:max "X" k:max => span (singleton (variableOne p k))
local notation:max "Q" k:max => (T k ⧸ X k)
local notation:max "C" k:max => AdicCompletion (span (singleton (p : Q k))) (Q k)

/-- Ordinary coefficient change after killing the original variable. -/
def mapVariableQuotient : Q K →+* Q L :=
  Ideal.quotientMap _ (AddMonoidAlgebra.mapRingHom _ σ) (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_span, Set.image_singleton]
    change span {AddMonoidAlgebra.mapRingHom _ σ (single _ (1 : K))} ≤ _
    rw [mapRingHom_single, map_one]
    exact le_rfl))

theorem mapVariableQuotient_mk (a : T K) :
    mapVariableQuotient p σ (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (AddMonoidAlgebra.mapRingHom _ σ a) := by rfl

/-- Coefficient change on the completed quotient. -/
def mapCompletedQuotient : C K →+* C L :=
  completedEvaluation p ((algebraMap (Q L) (C L)).comp (mapVariableQuotient p σ))

theorem mapCompletedQuotient_algebraMap (a : Q K) :
    mapCompletedQuotient p σ (algebraMap (Q K) (C K) a) =
      algebraMap (Q L) (C L) (mapVariableQuotient p σ a) :=
  AdicCompletion.liftOfComplete_algebraMap _ _ _

omit [NeZero p] in
theorem completedEvaluation_ext [IsHausdorff (span {(p : L)}) L]
    {g h : AdicCompletion (span {(p : K)}) K →+* L}
    (he : ∀ x : K, g (algebraMap _ _ x) = h (algebraMap _ _ x)) :
    g = h := by
  apply AdicCompletion.ringHom_ext (J := span {(p : L)}) (Submodule.fg_span_singleton (p : K))
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_span, Set.image_singleton, map_natCast]
  · exact RingHom.ext fun x ↦ he x

theorem mapCompletedQuotient_id :
    mapCompletedQuotient p (RingHom.id K) = RingHom.id (C K) := by
  apply completedEvaluation_ext p
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mapCompletedQuotient_algebraMap, mapVariableQuotient_mk, RingHom.id_apply]
  congr 2
  rw [← sum_coeff_single t, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ mapRingHom_single _ _ _)

theorem mapCompletedQuotient_comp :
    mapCompletedQuotient p (τ.comp σ) =
      (mapCompletedQuotient p τ).comp (mapCompletedQuotient p σ) := by
  apply completedEvaluation_ext p
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [RingHom.comp_apply, mapCompletedQuotient_algebraMap,
    mapCompletedQuotient_algebraMap, mapCompletedQuotient_algebraMap,
    mapVariableQuotient_mk, mapVariableQuotient_mk, mapVariableQuotient_mk]
  congr 2
  rw [← sum_coeff_single t, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [mapRingHom_single, mapRingHom_single, mapRingHom_single, RingHom.comp_apply]

end TauCeti.Prismatic.Nygaard.Coordinate
