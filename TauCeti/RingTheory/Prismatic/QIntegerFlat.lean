/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Polynomial.QInteger
public import TauCeti.RingTheory.PowerSeries.Flat
import TauCeti.RingTheory.AdicCompletion.Pow

/-!
# Flatness over the q-de Rham coefficient ring

For a p-adically complete p-torsion-free ring, a map from `O⟦X⟧` evaluating X
at q minus one is flat exactly when the q-integer is regular modulo p, provided
`O` is noetherian and p generates a maximal ideal. We give the change of ideals
needed to construct this evaluation on a q-divided algebra.
-/

public section

open PowerSeries Ideal

namespace TauCeti.QCrys

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] {q : A}

omit hp in
/-- The original ideal of definition lies in the ideal for evaluating at q minus one. -/
theorem span_qInteger_le_span_sub_one (p : ℕ) (q : A) :
    span {(p : A), qInteger q p} ≤ span {(p : A), q - 1} := by
  rw [span_insert, span_insert (x := (p : A)) (s := {q - 1})]
  refine sup_le le_sup_left ?_
  rw [span_singleton_le_iff_mem]
  have h := mem_span_singleton.mpr (sub_one_dvd_qInteger_sub_natCast q p)
  rw [← sub_add_cancel (qInteger q p) (p : A)]
  exact add_mem (mem_sup_right h) (mem_sup_left (mem_span_singleton_self _))

/-- The complementary power containment. -/
theorem sub_one_pow_mem_span_qInteger (p : ℕ) [Fact p.Prime] (q : A) :
    (q - 1) ^ (p - 1) ∈ span {(p : A), qInteger q p} := by
  obtain ⟨w, h⟩ := exists_qInteger_eq_natCast_mul_add_sub_one_pow p q
  have hm : qInteger q p ∈ span {(p : A), qInteger q p} := subset_span (by simp)
  rw [eq_sub_of_add_eq' h.symm]
  exact sub_mem hm (Ideal.mul_mem_right _ _ (subset_span (by simp)))

/-- Adic completeness passes to the ideal for power series evaluation. -/
theorem isAdicComplete_span_sub_one [IsAdicComplete (span {(p : A), qInteger q p}) A] :
    IsAdicComplete (span {(p : A), q - 1}) A := by
  have h := IsAdicComplete.sup_span_singleton_of_pow_mem (M := A)
    (sub_one_pow_mem_span_qInteger p q)
  convert h using 1
  refine le_antisymm ?_ (sup_le (span_qInteger_le_span_sub_one p q)
    (by rw [span_singleton_le_iff_mem]; exact subset_span (by simp)))
  rw [span_insert]
  exact sup_le_sup (by rw [span_singleton_le_iff_mem]; exact subset_span (by simp)) le_rfl

/-- Regularity of either parameter modulo p is equivalent to that of the other. -/
theorem isLeftRegular_qInteger_iff :
    IsLeftRegular (Ideal.Quotient.mk (span {(p : A)}) (qInteger q p)) ↔
    IsLeftRegular (Ideal.Quotient.mk (span {(p : A)}) (q - 1)) := by
  obtain ⟨w, hw⟩ := exists_qInteger_eq_natCast_mul_add_sub_one_pow p q
  rw [hw, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _),
    zero_mul, zero_add, map_pow, IsLeftRegular.pow_iff (Nat.sub_pos_of_lt hp.out.one_lt)]

variable {O : Type*} [CommRing O] [IsNoetherianRing O] [IsAdicComplete (span {(p : A)}) A]

/-- Flatness for a power series evaluation with cyclotomic parameter. -/
theorem flat_powerSeries_iff (hO : (span {(p : O)}).IsMaximal)
    (hreg : IsLeftRegular (p : A)) (f : O⟦X⟧ →+* A) (hf : f X = q - 1) :
    f.Flat ↔ IsLeftRegular (Ideal.Quotient.mk (span {(p : A)}) (qInteger q p)) := by
  algebraize [f]
  have halg : algebraMap O⟦X⟧ A = f := rfl
  have hcp : algebraMap O⟦X⟧ A (C (p : O)) = (p : A) := by rw [map_natCast, map_natCast]
  have : IsAdicComplete (span {C (p : O)}) A := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := A), map_span, Set.image_singleton, hcp]
    infer_instance
  have hr : IsSMulRegular A (C (p : O)) := by
    rw [← isSMulRegular_algebraMap_iff A, hcp]
    exact hreg.isSMulRegular
  rw [← halg, RingHom.flat_algebraMap_iff, flat_iff_isSMulRegular_quotSMulTop hO hr,
    isLeftRegular_qInteger_iff]
  unfold QuotSMulTop
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map,
    Ideal.map_span (s := {C (p : O)}), Set.image_singleton, hcp]
  change IsSMulRegular (A ⧸ span {(p : A)}) (X : O⟦X⟧) ↔ _
  rw [← isSMulRegular_algebraMap_iff (A ⧸ span {(p : A)}),
    IsScalarTower.algebraMap_apply O⟦X⟧ A (A ⧸ span {(p : A)}), halg, hf, isLeftRegular_iff]
  rfl

end TauCeti.QCrys
