/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear independence from the graded pieces of a filtration

Let `ι` be linearly ordered and let `v a` be a family of vectors for each `a : ι`. If `T a` is a
submodule that contains the families `v b` for `b > a`, and `v a` is linearly independent modulo
`T a`, then all the vectors together are linearly independent
(`linearIndependent_sigma_of_mkQ`). In the main example `T a` is the step `a + 1` of a decreasing
filtration, and `v a` consists of vectors of the step `a` whose classes in the `a`-th graded piece
are linearly independent.
-/

public section

/-- Families `v a` that are linearly independent modulo a submodule `T a` containing all later
families `v b`, `b > a`, are linearly independent together. -/
theorem linearIndependent_sigma_of_mkQ {R M ι : Type*} {κ : ι → Type*} [Ring R] [AddCommGroup M]
    [Module R M] [LinearOrder ι] {T : ι → Submodule R M} {v : ∀ a, κ a → M}
    (hT : ∀ ⦃a b⦄, a < b → ∀ j, v b j ∈ T a)
    (hv : ∀ a, LinearIndependent R ((T a).mkQ ∘ v a)) :
    LinearIndependent R fun q : Σ a, κ a ↦ v q.1 q.2 := by
  classical
  refine linearIndependent_iff'.2 fun s g hg ↦ ?_
  by_contra! hne
  -- Let `a` be the first index with a nonzero coefficient `g ⟨a, j⟩`.
  let t := s.filter (g · ≠ 0)
  have ht : (t.image Sigma.fst).Nonempty :=
    let ⟨q, hq, hq₀⟩ := hne
    ⟨q.1, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, hq₀⟩)⟩
  obtain ⟨q, hq, hqa⟩ := Finset.mem_image.1 (Finset.min'_mem _ ht)
  have hmin (q' : Σ a, κ a) (hq' : q' ∈ t) : q.1 ≤ q'.1 :=
    hqa ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq')
  -- Modulo `T a` the relation is one between the vectors of the family `v a`.
  have hli : LinearIndepOn R (fun q' : Σ a, κ a ↦ (T q.1).mkQ (v q'.1 q'.2)) {q' | q'.1 = q.1} :=
    (linearIndependent_equiv' (Equiv.sigmaSubtype q.1).symm rfl).1 (hv q.1)
  have hsum : ∑ q' ∈ t with q'.1 = q.1, g q' • (T q.1).mkQ (v q'.1 q'.2) = 0 := by
    rw [Finset.sum_filter_of_ne, Finset.sum_filter_of_ne]
    · simpa using congrArg (T q.1).mkQ hg
    · intro q' _ h h₀
      simp [h₀] at h
    · intro q' hq' h
      by_contra hne
      refine h ?_
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
        (hT ((hmin q' hq').lt_of_ne' hne) _), smul_zero]
  exact (Finset.mem_filter.1 hq).2 <| linearIndepOn_iff'.1 hli _ g (by simp) hsum q
    (Finset.mem_filter.2 ⟨hq, rfl⟩)
