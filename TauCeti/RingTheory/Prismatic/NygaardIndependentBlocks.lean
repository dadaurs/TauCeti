/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Algebra.Basic

/-!
# Detecting relations among translated blocks of a residue basis

If multiplication by a sequence of elements translates a block of
independent vectors to disjoint blocks, there is no nontrivial finite
relation with coefficients in the original span.
-/

public noncomputable section

open Submodule

namespace TauCeti.Prismatic.Nygaard

variable {K D ι : Type*} [CommRing K] [CommRing D] [Algebra K D]
  {V : ι → D} (hv : LinearIndependent K V)
  (w : ι → ℕ) (t : ℕ → ι → ι) (g : ℕ → D)
  (hi : ∀ n, Function.Injective (t n))
  (hw : ∀ n i, w i = 0 → w (t n i) = n)
  (hg : ∀ n i, w i = 0 → V i * g n = V (t n i))

include hv hi hw hg in
theorem independent_blocks {c : ℕ → D} (hc : ∀ n, c n ∈ span K (V '' {i | w i = 0}))
    {s : Finset ℕ} (h : ∑ n ∈ s, c n * g n = 0) {m : ℕ} (hm : m ∈ s) : c m = 0 := by
  have mul_mem (n : ℕ) {S : Set ι} (hs : ∀ i, w i = n → i ∈ S) :
      c n * g n ∈ span K (V '' S) := by
    suffices ∀ y ∈ span K (V '' {i | w i = 0}), y * g n ∈ span K (V '' S) from
      this _ (hc n)
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi', rfl⟩ := hx
      rw [hg n i hi']
      exact subset_span ⟨_, hs _ (hw n i hi'), rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul _ _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  have he : c m * g m = 0 := by
    have hd : Disjoint {i | w i = m} {i | w i ≠ m} :=
      Set.disjoint_left.mpr fun _ ha hb ↦ hb ha
    refine Submodule.disjoint_def.mp (hv.disjoint_span_image hd) _
      (mul_mem m fun _ hh ↦ hh) ?_
    rw [← Finset.add_sum_erase _ _ hm] at h
    rw [eq_neg_of_add_eq_zero_left h]
    apply Submodule.neg_mem
    exact Submodule.sum_mem _ fun n hn ↦ mul_mem n fun _ hh ↦
      fun hmul ↦ (Finset.mem_erase.mp hn).1 (hh.symm.trans hmul)
  obtain ⟨s', hs', l, hl⟩ := (Submodule.mem_span_image_iff_exists_fun K).mp (hc m)
  rw [← hl, Finset.sum_mul] at he
  have hu : LinearIndependent K (fun i : s' ↦ V (t m i)) :=
    (hv.comp (t m) (hi m)).comp _ Subtype.val_injective
  have hsum : ∑ i : s', l i • V (t m i) = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans he
    rw [smul_mul_assoc, hg m i (hs' i.property)]
  have hz := linearIndependent_iff'.mp hu _ l hsum
  rw [← hl]
  exact Finset.sum_eq_zero fun i hmem ↦ by rw [hz i hmem, zero_smul]

end TauCeti.Prismatic.Nygaard
