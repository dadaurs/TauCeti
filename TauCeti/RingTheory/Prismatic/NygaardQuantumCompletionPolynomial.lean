/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Ideal
public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionExhaustion

/-!
# Polynomial coefficients before completion

The quotient of a monoid algebra by a single monomial is free over
its coefficient ring. A dense change of coefficients preserves the
images of spans modulo powers of `p`. These two facts let us work
with polynomial coefficients in the flat exhaustion of a coordinate
quotient, without assuming flatness of the completed algebra.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

namespace TauCeti.Prismatic.Nygaard

/-- The remaining monomials form a basis over the coefficient ring. -/
theorem monomialQuotient_free (K : Type*) [CommRing K] {M : Type*} [AddCommMonoid M] (t : M) :
    Module.Free K (AddMonoidAlgebra K M ⧸ span {of' K M t}) := by
  let D := Set.range (fun i : M ↦ i + t)
  have ht : ∀ a i, i ∈ D → a + i ∈ D := by
    rintro a _ ⟨i, rfl⟩
    exact ⟨a + i, add_assoc _ _ _⟩
  have he : span {of' K M t} = span (of' K M '' D) := by
    apply le_antisymm
    · exact (span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨t, ⟨0, zero_add t⟩, rfl⟩)
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine mem_span_singleton.mpr ⟨of' K M i, ?_⟩
      rw [mul_comm, of'_apply, of'_apply, of'_apply, single_mul_single, one_mul]
  rw [he]
  exact Module.Free.of_basis (quotientSpanOf'ImageBasis K ht)

variable {S B L ι : Type*} [CommRing S] [CommRing B] [CommRing L]
  [Algebra B L] [Algebra S L] (p : ℕ) (e : S →+* B)
  (he : ∀ a, algebraMap B L (e a) = algebraMap S L a)
  (hd : ∀ a : B, ∃ c, (p : B) ∣ a - e c)

include he hd in
/-- Approximate a span over the larger coefficient algebra by the
same span over the original coefficients to any prescribed precision. -/
theorem span_scalar_approx (s : Set L) (n : ℕ) (x : L) (hx : x ∈ Submodule.span B s) :
    ∃ y ∈ Submodule.span S s, (p : L) ^ n ∣ x - y := by
  have ha (n : ℕ) (a : B) : ∃ c, (p : B) ^ n ∣ a - e c := by
    induction n generalizing a with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨b, z, hz⟩ := hd a
      obtain ⟨c, hc⟩ := ih z
      refine ⟨b + p * c, ?_⟩
      rw [map_add, map_mul, map_natCast, ← sub_sub, hz, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hc
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨x, Submodule.subset_span hx, by rw [sub_self]; exact dvd_zero _⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [sub_zero]; exact dvd_zero _⟩
  | add x z _ _ hx hz =>
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨w, hw, hzw⟩ := hz
    exact ⟨y + w, Submodule.add_mem _ hy hw, by rw [add_sub_add_comm]; exact dvd_add hxy hzw⟩
  | smul a x _ hx =>
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨c, hc⟩ := ha n a
    have hd' := map_dvd (algebraMap B L) hc
    rw [map_pow, map_natCast, map_sub, he] at hd'
    refine ⟨c • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_add_sub_cancel _ (algebraMap B L a * y),
      ← mul_sub, ← sub_mul]
    exact dvd_add (hxy.mul_left _) (hd'.mul_right _)

include he hd in
theorem span_surjective_mod_of_scalar_approx (s : Set L)
    (hs : ∀ x : L, ∃ y ∈ Submodule.span B s, (p : L) ∣ x - y) :
    ∀ x : L, ∃ y ∈ Submodule.span S s, (p : L) ∣ x - y := by
  intro x
  obtain ⟨z, hz, hx⟩ := hs x
  obtain ⟨y, hy, h⟩ := span_scalar_approx p e he hd s 1 z hz
  rw [pow_one] at h
  exact ⟨y, hy, by rw [← sub_add_sub_cancel x z y]; exact dvd_add hx h⟩

variable {g : ι → L} (hr : ∀ c : S, (p : L) ∣ algebraMap S L c → (p : S) ∣ c)
  (hi : ∀ (s : Finset ι) (c : ι → B), (p : L) ∣ ∑ i ∈ s, c i • g i →
    ∀ i ∈ s, (p : B) ∣ c i)

include he hi hr in
theorem coefficients_of_reflects (s : Finset ι) (c : ι → S)
    (hc : (p : L) ∣ ∑ i ∈ s, c i • g i) :
    ∀ i ∈ s, (p : S) ∣ c i := by
  have hm : (p : L) ∣ ∑ i ∈ s, e (c i) • g i := by
    simp_rw [Algebra.smul_def, he, ← Algebra.smul_def]
    exact hc
  intro i h
  apply hr
  rw [← he]
  simpa only [map_natCast] using map_dvd (algebraMap B L) (hi s (fun j ↦ e (c j)) hm i h)

end TauCeti.Prismatic.Nygaard
