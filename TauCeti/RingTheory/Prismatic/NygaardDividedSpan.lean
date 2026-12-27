/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCoordinateScalars

/-!
# The filtration by spans of divided powers

Work over an arbitrary coefficient ring. The binomial law on a
sequence of divided powers makes the increasing filtration by
their spans multiplicative.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

variable (S : Type*) {L : Type*} [CommRing S] [CommRing L] [Algebra S L] (g : ℕ → L)

/-- The span of divided powers of order at most `n`. -/
def dividedSpan (n : ℕ) : Submodule S L :=
  Submodule.span S (g '' Set.Iic n)

theorem dividedSpan_zero : dividedSpan S g 0 = Submodule.span S {g 0} := by
  have h : Set.Iic (0 : ℕ) = {0} := by ext; simp
  rw [dividedSpan, h, Set.image_singleton]

theorem dividedSpan_succ (n : ℕ) :
    dividedSpan S g (n + 1) = dividedSpan S g n ⊔ Submodule.span S {g (n + 1)} := by
  have h : Set.Iic (n + 1) = Set.Iic n ∪ {n + 1} := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [dividedSpan, h, Set.image_union, Set.image_singleton, Submodule.span_union]
  rfl

theorem dividedSpan_mono : Monotone (dividedSpan S g) :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem mem_dividedSpan {i n : ℕ} (hi : i ≤ n) : g i ∈ dividedSpan S g n :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem mul_mem_dividedSpan (hg : ∀ i j, g i * g j = ((i + j).choose j : L) * g (i + j))
    {m n : ℕ} {a b : L} (ha : a ∈ dividedSpan S g m) (hb : b ∈ dividedSpan S g n) :
    a * b ∈ dividedSpan S g (m + n) := by
  induction ha using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ih jh => rw [add_mul]; exact add_mem ih jh
  | smul c a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ih jh => rw [mul_add]; exact add_mem ih jh
    | smul c a _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
    | mem b hb =>
      obtain ⟨j, hj, rfl⟩ := hb
      rw [hg, ← nsmul_eq_mul]
      exact nsmul_mem (mem_dividedSpan S g (Nat.add_le_add hi hj)) _

theorem dividedSpan_zero_range (h : g 0 = 1) :
    (dividedSpan S g 0 : Set L) = Set.range (algebraMap S L) := by
  rw [dividedSpan_zero, h]
  ext z
  change z ∈ Submodule.span S {(1 : L)} ↔ _
  rw [Submodule.mem_span_singleton]
  simp only [Algebra.smul_def, mul_one, Set.mem_range]

theorem dividedSpan_fg (n : ℕ) : (dividedSpan S g n).FG := by
  induction n with
  | zero => rw [dividedSpan_zero]; exact Submodule.fg_span_singleton _
  | succ n ih =>
    rw [dividedSpan_succ]
    exact ih.sup (Submodule.fg_span_singleton _)

end TauCeti.Prismatic.Nygaard
