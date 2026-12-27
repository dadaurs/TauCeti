/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.QPDPair
public import TauCeti.RingTheory.DeltaRing.DeltaLocus

import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.Prismatic.Bounded
import TauCeti.RingTheory.Prismatic.QIntegerFlat

/-!
# Evaluation from the q-de Rham pair

A coefficient homomorphism from the p-adic integers extends uniquely to
a morphism from the q-de Rham pair. Even in the presence of p-torsion,
the equation δ(q) = 0 suffices for compatibility with δ by density.
-/

public section

open PowerSeries Ideal

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D]

local notation "R" => ℤ_[p]⟦X⟧
local notation "J" => span {(p : R), (X : R)}

/-- Every subring of the q-de Rham power series ring containing the
variable surjects onto every quotient by a power of (p, X). -/
theorem exists_approx_powerSeries (S : Subring R) (hX : (X : R) ∈ S) (n : ℕ) (a : R) :
    ∃ b ∈ S, a - b ∈ J ^ n := by
  induction n generalizing a with
  | zero => exact ⟨0, S.zero_mem, by simp⟩
  | succ n ih =>
    let y := PowerSeries.mk fun i ↦ coeff (i + 1) a
    let m := (constantCoeff a).zmodRepr
    have h := PadicInt.sub_zmodRepr_mem (constantCoeff a)
    rw [PadicInt.maximalIdeal_eq_span_p, mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    have he : a = X * y + ((p : R) * C r + (m : R)) := by
      have hc : C (constantCoeff a) = (p : R) * C r + m := by
        simpa only [map_add, map_mul, map_natCast] using
          congrArg (C («R» := ℤ_[p])) (sub_eq_iff_eq_add.mp hr)
      exact (eq_X_mul_shift_add_const a).trans (congrArg (X * y + ·) hc)
    obtain ⟨b, hb, hby⟩ := ih y
    obtain ⟨c, hc, hcr⟩ := ih (C r)
    refine ⟨X * b + ((p : R) * c + (m : R)), add_mem (mul_mem hX hb)
      (add_mem (mul_mem (natCast_mem S _) hc) (natCast_mem S _)), ?_⟩
    rw [he, add_sub_add_comm, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub, pow_succ']
    exact add_mem (Ideal.mul_mem_mul (subset_span (by simp)) hby)
      (Ideal.mul_mem_mul (subset_span (by simp)) hcr)

namespace DeltaRing

/-- Evaluation at a δ-constant q gives a δ-map on the entire power series
ring provided the target is separated for the evaluation ideal. -/
theorem isDeltaMap_qDeRham {q : D} [IsHausdorff (span {(p : D), q - 1}) D]
    (hq : delta p q = 0) (f : R →+* D) (hf : f X = q - 1) :
    letI := qDeRham p
    IsDeltaMap p f := by
  let := qDeRham p
  have he : (1 + X : R) ∈ deltaLocus p f := by
    rw [mem_deltaLocus, delta_one_add_X_qDeRham, map_zero, map_add, map_one, hf,
      add_sub_cancel, hq]
  have hX : (X : R) ∈ deltaLocus p f := by
    simpa only [add_sub_cancel_left] using sub_mem he (one_mem (deltaLocus p f))
  exact isDeltaMap_of_dense f («J» := span {(p : D), q - 1}) (I := J) (subset_span (by simp))
    (by rw [map_span, Set.image_pair, map_natCast, hf])
    (exists_approx_powerSeries _ hX)

end DeltaRing

namespace QCrys.QPDPair

variable (P : QPDPair p D)

/-- The ideal used to evaluate power series in every q-PD pair. -/
theorem isAdicComplete_pair_sub_one : IsAdicComplete (span {(p : D), P.q - 1}) D := by
  have h := P.isBounded_prism.isAdicComplete
  rw [prism_ideal, ← span_insert] at h
  exact isAdicComplete_span_sub_one

/-- A map out of the q-de Rham pair is evaluation at q minus one. -/
theorem hom_qDeRham_apply_X :
    letI := DeltaRing.qDeRham p
    ∀ g : Hom (qDeRham p) P, g X = P.q - 1 := by
  let := DeltaRing.qDeRham p
  intro g
  have h := g.apply_q
  rw [qDeRham_q, map_add, map_one] at h
  exact eq_sub_of_add_eq' h

/-- Each coefficient map extends uniquely to a morphism from the q-de Rham pair. -/
theorem existsUnique_qDeRhamHom (k : ℤ_[p] →+* D) :
    letI := DeltaRing.qDeRham p
    ∃! g : Hom (qDeRham p) P, g.toRingHom.comp C = k := by
  let := DeltaRing.qDeRham p
  let I := span {(p : D), P.q - 1}
  have : IsAdicComplete I D := P.isAdicComplete_pair_sub_one
  have hI : P.q - 1 ∈ I := subset_span (by simp)
  let f := adicEval₂Hom k I hI
  have hf : f X = P.q - 1 := adicEval₂Hom_X _ _ _
  let g : Hom (qDeRham p) P :=
    { toRingHom := f
      isDeltaMap := DeltaRing.isDeltaMap_qDeRham P.delta_q_eq_zero f hf
      map_q := by rw [qDeRham_q, map_add, map_one, hf, add_sub_cancel]
      map_ideal_le := by
        rw [qDeRham_ideal, map_span, Set.image_singleton, hf]
        exact P.span_sub_one_le }
  refine ⟨g, adicEval₂Hom_comp_C _ _ _, fun G hG ↦ Hom.ext ?_⟩
  exact eq_adicEval₂Hom k I hI hG (P.hom_qDeRham_apply_X G)

end QCrys.QPDPair

end TauCeti
