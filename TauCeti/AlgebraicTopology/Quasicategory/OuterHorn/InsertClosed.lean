/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Core

import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.InsertClosed

/-!
# Extending maps from subcomplexes of a simplex closed under joining the first vertex

Let `A` be a subcomplex of `Δ[n]` which contains, with every face, the face spanned by it and the
vertex `0`. Then `Δ[n]` is obtained from `A` by attaching simplices along outer horns `Λ[d, 0]`. A
map from `A` to a quasicategory extends to `Δ[n]` as soon as the initial edges of these horns are
sent to equivalences (`SSet.Quasicategory.exists_ext_of_insert_zero`).
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.Quasicategory

/-- Let `A` be a subcomplex of `Δ[n]` which contains all vertices and, with every face, the face
spanned by it and the vertex `0`, and let `f` be a map from `A` to a quasicategory. Suppose that `f` sends
the edge from `0` to `k` to an equivalence whenever `k` is the first vertex of a face which does not
belong to `A`. Then `f` extends to `Δ[n]`. -/
theorem exists_ext_of_insert_zero {C : SSet.{u}} [Quasicategory C] {n : ℕ}
    {A : (Δ[n] : SSet.{u}).Subcomplex} (f : (A : SSet.{u}) ⟶ C)
    (h : ∀ I, I.Nonempty → stdSimplex.face I ≤ A → stdSimplex.face (insert 0 I) ≤ A)
    (h₀ : ∀ k, stdSimplex.face {k} ≤ A)
    (hf : ∀ (x : Δ[n] _⦋1⦌) (hx : x ∈ A.obj (op ⦋1⦌)) (I : Finset (Fin (n + 1))), x 0 = 0 →
      ¬ stdSimplex.face I ≤ A → x 1 ∈ I → (∀ i ∈ I, x 1 ≤ i) →
        (Edge.mk' (f.app _ ⟨x, hx⟩)).IsEquivalence) :
    ∃ g : Δ[n] ⟶ C, A.ι ≫ g = f := by
  classical
  induction hk : (Finset.univ.filter fun I ↦ ¬ stdSimplex.face I ≤ A).card using
    Nat.strong_induction_on generalizing A with
  | _ k ih =>
  by_cases hA : A = ⊤
  · subst hA
    exact ⟨inv (Subcomplex.ι _) ≫ f, by simp⟩
  obtain ⟨τ, hτ, hmin⟩ := (Finset.univ.filter fun I ↦ ¬ stdSimplex.face.{u} I ≤ A).exists_min_image
    Finset.card (by
      by_contra h'
      refine hA (top_le_iff.1 fun ⟨⟨d⟩⟩ x _ ↦ ?_)
      by_contra hx'
      refine h' ⟨Finset.univ.image x, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine fun h'' ↦ hx' (h'' _ ?_)
      rw [stdSimplex.mem_face_iff]
      simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ hmin
  have hτ' {I : Finset (Fin (n + 1))} (hI : I ⊂ τ) : stdSimplex.face (insert 0 I) ≤ A := by
    obtain rfl | hI' := I.eq_empty_or_nonempty
    · exact h₀ 0
    · refine h _ hI' ?_
      by_contra h'
      exact (Finset.card_lt_card hI).not_ge (hmin I h')
  have hv : 0 ∉ τ := fun hv ↦ hτ (by
    simpa [Finset.insert_erase hv] using hτ' (Finset.erase_ssubset hv))
  obtain ⟨d, g, i, a, b, hg, hg', hi, sq, hb⟩ := exists_isPushout_insert 0 hτ hv fun I hI ↦ hτ' hI
  -- The vertex `0` is the first vertex of the horn.
  obtain rfl : i = 0 := by
    refine le_antisymm ?_ (Fin.zero_le _)
    rw [← hg.le_iff_le, hi]
    exact Fin.zero_le _
  have hgτ {j : Fin (d + 1)} (hj : j ≠ 0) : g.toOrderHom j ∈ τ :=
    (Finset.mem_insert.1 ((hg' _).2 ⟨j, rfl⟩)).resolve_left
      fun h ↦ hj (hg.injective (h.trans hi.symm))
  obtain ⟨σ, hσ⟩ : ∃ σ, a ≫ f = Λ[d, 0].ι ≫ σ := by
    obtain _ | d := d
    · refine absurd ?_ hτ
      obtain rfl : τ = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ by
        obtain ⟨j, rfl⟩ := (hg' k).1 (Finset.mem_insert_of_mem hk)
        rw [Subsingleton.elim (α := Fin 1) j 0, hi] at hk
        exact hv hk
      simp
    refine Quasicategory.exists_fill_of_ne_last (Fin.last_pos).ne (a ≫ f) fun _ H ↦ ?_
    let e := horn.edge.{u} (d + 1) 0 0 1 (Fin.zero_le _) H
    have ha (j : Fin 2) : (a.app _ e).val j = g.toOrderHom (e.val j) :=
      congr($(sq.w =≫ Subcomplex.ι _).app _ e j).trans congr($(Λ[d + 1, 0].ι ≫= hb).app _ e j)
    refine hf (a.app _ e).val (a.app _ e).property τ ((ha 0).trans hi) hτ ?_ fun k hk ↦ ?_
    · rw [ha]
      exact hgτ (j := 1) (by simp)
    · obtain ⟨j, rfl⟩ := (hg' k).1 (Finset.mem_insert_of_mem hk)
      rw [ha]
      exact hg.monotone (Fin.one_le_of_ne_zero fun h' ↦ hv (by rwa [h', hi] at hk))
  let f' := sq.desc f σ hσ
  have hf' : Subcomplex.homOfLE le_sup_left ≫ f' = f := sq.inl_desc _ _ _
  obtain ⟨l, hl⟩ := ih _ (by
    rw [← hk]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun I hI ↦ ?_, fun h' ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      exact fun h' ↦ hI (h'.trans le_sup_left)
    · have := (Finset.ext_iff.1 h' τ).2 (by simpa using hτ)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this (((stdSimplex.face_le_face_iff _ _).2 (Finset.subset_insert _ _)).trans
        le_sup_right)) f' (fun I hI₀ hI ↦ by
    obtain hI | hI := (stdSimplex.face_le_sup_iff hI₀).1 hI
    · exact (h I hI₀ hI).trans le_sup_left
    · exact ((stdSimplex.face_le_face_iff _ _).2 (Finset.insert_subset
        (Finset.mem_insert_self _ _) ((stdSimplex.face_le_face_iff _ _).1 hI))).trans le_sup_right)
    (fun k ↦ (h₀ k).trans le_sup_left) (fun x hx I hx₀ hI hx₁ hx₂ ↦ by
      -- Edges starting at `0` which belong to the new face already belong to `A`.
      have hxA : x ∈ A.obj (op ⦋1⦌) := by
        obtain hx | hx := hx
        · exact hx
        rw [stdSimplex.mem_face_iff] at hx
        have hx' : stdSimplex.face (insert 0 {x 1}) ≤ A := by
          obtain hx' | hx' := Finset.mem_insert.1 (hx 1)
          · rw [hx']
            simpa using h₀ 0
          · refine hτ' (Finset.ssubset_iff_subset_ne.2 ⟨by simpa using hx', ?_⟩)
            rintro rfl
            exact hτ (h₀ _)
        refine hx' _ ?_
        rw [stdSimplex.mem_face_iff]
        intro j
        obtain rfl | rfl : j = 0 ∨ j = 1 := by
          fin_cases j <;> simp
        · simp [hx₀]
        · simp
      have := hf x hxA I hx₀ (fun h' ↦ hI (h'.trans le_sup_left)) hx₁ hx₂
      rw [← hf'] at this
      exact this) rfl
  exact ⟨l, by rw [← hf', ← hl]; rfl⟩

end SSet.Quasicategory
