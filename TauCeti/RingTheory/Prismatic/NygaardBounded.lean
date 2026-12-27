/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Bounded
public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Ideal.Span.Pair

/-!
# Adic estimates for divided Frobenius in bounded prisms

In a bounded prism oriented by `d`, the torsion bound on the reduction
controls division by every power of `d` on its image. This supplies
the continuity needed to divide coefficients of a completed expansion.
It gives a uniform estimate for all the divided Frobenius maps on the
Nygaard filtration, with precision loss linear in the Nygaard degree.
-/

public section

namespace TauCeti.Prism.IsBounded

open Ideal Prismatic.Nygaard DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (h : P.IsBounded) (d : P.Orientation)

local notation "J" => span {(p : A), d.gen}
local notation "φ" => DeltaRing.frobenius p A

include h in
/-- A linear estimate for division by all powers of the orientation. The
constant is independent of the choice of orientation. -/
theorem exists_pow_mem_of_pow_mul_mem :
    ∃ r : ℕ, ∀ d : P.Orientation, ∀ i k : ℕ, ∀ a : A,
      d.gen ^ i * a ∈ span {(p : A), d.gen} ^ (2 * k + r * i) →
        a ∈ span {(p : A), d.gen} ^ k := by
  obtain ⟨N, hN⟩ := h.exists_forall_pow_mul_mem_pow
  refine ⟨N + 1, fun d i k a ha ↦ ?_⟩
  rw [show 2 * k + (N + 1) * i = k + N * i + (k + i) by ring] at ha
  obtain ⟨b, c, he⟩ := mem_span_pair.mp
    (span_pair_pow_add_le_span_pow_pair (p : A) d.gen (k + N * i) (k + i) ha)
  have hb : (p : A) ^ (k + N * i) * b ∈ P.ideal ^ i := by
    rw [d.ideal_eq, span_singleton_pow, mem_span_singleton, mul_comm, eq_sub_of_add_eq he,
      pow_add]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hc := hN i _ _ hb
  rw [d.ideal_eq, span_singleton_pow, mem_span_singleton] at hc
  obtain ⟨z, hz⟩ := hc
  have heq : a = z * (p : A) ^ k + c * d.gen ^ k := by
    apply (d.isRegular.pow i).left
    change d.gen ^ i * a = _
    rw [← he, pow_add, pow_add, mul_comm b, mul_assoc, hz]
    ring
  exact span_pow_pair_le_span_pair_pow (p : A) d.gen k
    (mem_span_pair.mpr ⟨z, c, heq.symm⟩)

include h in
/-- Division by the orientation on its image is continuous for the
`(p,d)`-adic topology, including when the reduction has p-torsion. -/
theorem exists_pow_mem_of_mul_mem (k : ℕ) :
    ∃ l : ℕ, ∀ a : A, d.gen * a ∈ J ^ l → a ∈ J ^ k := by
  obtain ⟨r, hr⟩ := h.exists_pow_mem_of_pow_mul_mem
  exact ⟨2 * k + r * 1, by simpa only [pow_one] using hr d 1 k⟩

private theorem frobenius_mem_pow {k : ℕ} {x : A} (hx : x ∈ J ^ k) :
    φ x ∈ J ^ k := by
  have hφ : (J).map φ ≤ J := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, span_le]
    intro a ha
    rcases ha with rfl | ha
    · exact subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp ha, frobenius_apply]
      exact add_mem (Ideal.pow_mem_of_mem _ (subset_span (by simp)) _ hp.out.pos)
        (Ideal.mul_mem_right _ _ (subset_span (by simp)))
  exact pow_right_mono hφ k (Ideal.map_pow φ J k ▸ mem_map_of_mem φ hx)

include h in
/-- A common continuity estimate for all divided Frobenius maps, measured
using the subspace topology on the Nygaard ideals. -/
theorem exists_dividedFrobenius_mem_pow :
    ∃ r : ℕ, ∀ i k : ℕ, ∀ x : fil φ (span {d.gen}) i,
      (x : A) ∈ J ^ (2 * k + r * i) → dividedFrobenius φ d.isRegular i x ∈ J ^ k := by
  obtain ⟨r, hr⟩ := h.exists_pow_mem_of_pow_mul_mem
  refine ⟨r, fun i k x hx ↦ hr d i k _ ?_⟩
  rw [pow_mul_dividedFrobenius]
  exact frobenius_mem_pow d hx

end TauCeti.Prism.IsBounded
