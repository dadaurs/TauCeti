/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQPDPair
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# The first Nygaard ideal modulo a q-PD thickening

Enlarging an admissible ideal to the first Nygaard ideal does not change
the reduced special fiber. Each element added is killed by the p-th power
modulo the original ideal and p. When the original ideal is the prism
ideal itself, enlargement is trivial exactly for a reduced quotient.
-/

public section

namespace TauCeti.QCrys.QPDPair

open Ideal DeltaRing

variable {D : Type*} [CommRing D] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p D]
  (P : QPDPair p D)

theorem qInteger_sub_natCast_mem : qInteger P.q p - p ∈ P.ideal :=
  P.span_sub_one_le (mem_span_singleton.mpr (sub_one_dvd_qInteger_sub_natCast P.q p))

/-- On the q-PD quotient the ideal of the prism becomes the ideal of p. -/
theorem prism_ideal_le_iff_natCast_mem : P.prism.ideal ≤ P.ideal ↔ (p : D) ∈ P.ideal := by
  rw [prism_ideal, span_singleton_le_iff_mem]
  exact ⟨fun h ↦ by simpa using P.ideal.sub_mem h P.qInteger_sub_natCast_mem,
    fun h ↦ by simpa using P.ideal.add_mem P.qInteger_sub_natCast_mem h⟩

theorem sup_prism_ideal : P.ideal ⊔ P.prism.ideal = P.ideal ⊔ span {(p : D)} := by
  rw [prism_ideal]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [span_singleton_le_iff_mem]
    simpa using (P.ideal ⊔ span {(p : D)}).add_mem (mem_sup_left P.qInteger_sub_natCast_mem)
      (mem_sup_right (mem_span_singleton_self _))
  · rw [span_singleton_le_iff_mem]
    simpa using (P.ideal ⊔ span {qInteger P.q p}).sub_mem
      (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left P.qInteger_sub_natCast_mem)

/-- Every new element has zero p-th power on the special fiber. -/
theorem pow_mem_sup_of_mem_nygaard {x : D} (hx : x ∈ P.withNygaardIdeal.ideal) :
    x ^ p ∈ P.ideal ⊔ span {(p : D)} := by
  apply pow_mem_of_le_comap_frobenius (mem_sup_right (mem_span_singleton_self _)) _ hx
  rw [← sup_prism_ideal]
  intro y hy
  apply mem_sup_right
  rw [prism_ideal, mem_span_singleton]
  rw [withNygaardIdeal_ideal, mem_frobeniusPreimageIdeal] at hy
  exact hy

/-- The two special fibers have the same radical. -/
theorem radical_nygaard_sup_natCast :
    (P.withNygaardIdeal.ideal ⊔ span {(p : D)}).radical =
      (P.ideal ⊔ span {(p : D)}).radical := by
  refine le_antisymm ?_ (radical_mono (sup_le_sup_right
    (P.ideal_le_withNygaardIdeal (P' := P) rfl) _))
  rw [radical_le_radical_iff]
  exact sup_le (fun _ hx ↦ ⟨p, P.pow_mem_sup_of_mem_nygaard hx⟩)
    (le_sup_right.trans le_radical)

theorem withNygaardIdeal_eq_of_isRadical (h : P.ideal.IsRadical) (hpD : (p : D) ∈ P.ideal) :
    P.withNygaardIdeal = P := by
  refine QPDPair.ext P.withNygaardIdeal_q
    (le_antisymm ?_ (P.ideal_le_withNygaardIdeal (P' := P) rfl))
  intro x hx
  have H := P.pow_mem_sup_of_mem_nygaard hx
  rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _).mpr hpD)] at H
  exact h ⟨p, H⟩

/-- In particular, for a crystalline pair with ideal (p), enlargement
to the Nygaard ideal is trivial exactly for reduced reduction modulo p. -/
theorem withNygaardIdeal_eq_iff_isReduced (he : P.ideal = P.prism.ideal) :
    P.withNygaardIdeal = P ↔ IsReduced (D ⧸ P.ideal) := by
  have hm := P.prism_ideal_le_iff_natCast_mem.mp he.ge
  rw [← Ideal.isRadical_iff_quotient_reduced]
  refine ⟨fun h ↦ ?_, fun h ↦ P.withNygaardIdeal_eq_of_isRadical h hm⟩
  rw [Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt]
  intro x hx
  have hf : DeltaRing.frobenius p D x ∈ P.ideal := by
    rw [frobenius_apply]
    exact P.ideal.add_mem hx (P.ideal.mul_mem_right _ hm)
  rw [← h, withNygaardIdeal_ideal_eq_fil, Prismatic.Nygaard.fil_one, mem_comap, ← he]
  exact hf

end TauCeti.QCrys.QPDPair
