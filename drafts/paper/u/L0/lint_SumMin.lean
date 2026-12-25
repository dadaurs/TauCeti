import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
import TauCeti.Algebra.Order.BigOperators.Majorization
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Majorization and truncated sums

For two finite families `a` and `b` with the same total, `a` is majorized by `b` exactly when
`∑ i, min c (b i) ≤ ∑ i, min c (a i)` for every `c`. For families of natural numbers the truncated
sum `∑ i, min c (a i)` counts the boxes in the first `c` columns of the Young diagram with rows
`a i`, so this is the comparison of partitions column by column. It is the form in which
majorization bounds the types of torsion modules over a discrete valuation ring, where
`∑ i, min c (a i)` is the length of `M ⧸ 𝔪 ^ c M` for `M = ∏ i, R ⧸ 𝔪 ^ a i`.

Majorization is a preorder which does not see the order of the members of a family. On antitone
tuples it is a partial order, and only finitely many families of natural numbers are majorized by a
given one.

## Main results

* `TauCeti.majorizes_iff_forall_sum_min_le`: majorization in terms of truncated sums.
* `TauCeti.Majorizes.eq_of_antitone`: majorization is antisymmetric on antitone tuples.
* `TauCeti.finite_setOf_majorizes`: a family of natural numbers majorizes finitely many families.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), §§1.A and 4.B.
-/



open Finset

namespace TauCeti

variable {ι M : Type*} [Fintype ι] [AddCommMonoid M] [LinearOrder M]

section Truncation

variable [DecidableEq ι]

/-- Truncating at `c` the members of a family on a set `T` and dropping the truncation off `T`
bounds the truncated sum. -/
private theorem sum_min_le_card_nsmul_add [IsOrderedAddMonoid M] (a : ι → M) (c : M)
    (T : Finset ι) : ∑ i, min c (a i) ≤ #T • c + ∑ i ∈ Tᶜ, a i := by
  rw [← sum_add_sum_compl T, ← sum_const]
  exact add_le_add (sum_le_sum fun _ _ ↦ min_le_left _ _) (sum_le_sum fun _ _ ↦ min_le_right _ _)

/-- If `c` separates the members of a family on `T` from those off `T`, the sum truncated at `c` is
`#T • c` plus the sum off `T`. -/
private theorem sum_min_eq_card_nsmul_add {a : ι → M} {c : M} {T : Finset ι}
    (hT : ∀ i ∈ T, c ≤ a i) (hT' : ∀ i ∉ T, a i ≤ c) :
    ∑ i, min c (a i) = #T • c + ∑ i ∈ Tᶜ, a i := by
  rw [← sum_add_sum_compl T, ← sum_const]
  exact congrArg₂ _ (sum_congr rfl fun i hi ↦ min_eq_left (hT i hi))
    (sum_congr rfl fun i hi ↦ min_eq_right (hT' i (mem_compl.mp hi)))

/-- For families with the same total, comparing the sums over two sets of indices is the opposite
comparison over their complements. -/
private theorem sum_le_sum_iff_sum_compl_le [IsOrderedCancelAddMonoid M] {a b : ι → M}
    (h : ∑ i, a i = ∑ i, b i) (S T : Finset ι) :
    ∑ i ∈ S, a i ≤ ∑ i ∈ T, b i ↔ ∑ i ∈ Tᶜ, b i ≤ ∑ i ∈ Sᶜ, a i := by
  rw [← sum_add_sum_compl S, ← sum_add_sum_compl T] at h
  rw [← add_le_add_iff_right (∑ i ∈ Sᶜ, a i), h, add_le_add_iff_left]

end Truncation

/-- **Majorization in terms of truncated sums.** A finite family `a` is majorized by `b` exactly
when they have the same total and `∑ i, min c (b i) ≤ ∑ i, min c (a i)` for every `c`. -/
theorem majorizes_iff_forall_sum_min_le [IsOrderedCancelAddMonoid M] {a b : ι → M} :
    Majorizes a b ↔ ∑ i, a i = ∑ i, b i ∧ ∀ c, ∑ i, min c (b i) ≤ ∑ i, min c (a i) := by
  classical
  refine ⟨fun h ↦ ⟨h.sum, fun c ↦ ?_⟩, fun ⟨hsum, h⟩ ↦ ⟨hsum, fun k ↦ ?_⟩⟩
  · -- Compare the members of `a` above `c` with as many members of `b`.
    set S := univ.filter fun i ↦ c < a i
    obtain ⟨T, hT, hle⟩ : ∃ T : Finset ι, #T = #S ∧ ∑ i ∈ S, a i ≤ ∑ i ∈ T, b i := by
      rcases (card_le_univ S).lt_or_eq with hlt | heq
      · obtain ⟨T, hT, hTsum⟩ := exists_sum_eq_maxSubsetSum ⟨#S, hlt⟩ b
        exact ⟨T, hT, (sum_le_maxSubsetSum rfl).trans ((h.sums _).trans_eq hTsum.symm)⟩
      · exact ⟨S, rfl, by rw [eq_univ_of_card S heq, h.sum]⟩
    rw [sum_min_eq_card_nsmul_add (a := a) (T := S) (fun i hi ↦ (mem_filter.mp hi).2.le)
      fun i hi ↦ not_lt.mp fun hc ↦ hi (mem_filter.mpr ⟨mem_univ i, hc⟩), ← hT]
    exact (sum_min_le_card_nsmul_add b c T).trans
      (add_le_add_right ((sum_le_sum_iff_sum_compl_le h.sum S T).mp hle) _)
  · -- Truncate at the least of the `k` largest members of `b`.
    obtain ⟨T, hT, hTsum⟩ := exists_sum_eq_maxSubsetSum k b
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [maxSubsetSum_of_val_eq_zero hT.symm, maxSubsetSum_of_val_eq_zero hT.symm]
    obtain ⟨j, hj, hmin⟩ := T.exists_min_image b hne
    refine maxSubsetSum_le_iff.mpr fun S hS ↦ ?_
    rw [← hTsum, sum_le_sum_iff_sum_compl_le hsum, ← add_le_add_iff_left (#T • b j),
      ← sum_min_eq_card_nsmul_add hmin fun i hi ↦ le_of_sum_eq_maxSubsetSum hT hTsum hi hj]
    exact (h _).trans ((sum_min_le_card_nsmul_add a _ S).trans_eq (by rw [hS, hT]))

/-- **Majorization is antisymmetric on antitone tuples.** -/
theorem Majorizes.eq_of_antitone [IsOrderedCancelAddMonoid M] {n : ℕ} {a b : Fin n → M}
    (hab : Majorizes a b) (hba : Majorizes b a) (ha : Antitone a) (hb : Antitone b) : a = b := by
  obtain ⟨σ, rfl⟩ := majorizes_both_iff_exists_perm.mp ⟨hab, hba⟩
  exact Tuple.unique_antitone (τ := 1) ha hb

/-- A finite family of natural numbers majorizes only finitely many families. -/
theorem finite_setOf_majorizes (b : ι → ℕ) : {a : ι → ℕ | Majorizes a b}.Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_Iic (∑ i, b i)).subset fun _ h i ↦
    h.sum ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

end TauCeti
#lint
