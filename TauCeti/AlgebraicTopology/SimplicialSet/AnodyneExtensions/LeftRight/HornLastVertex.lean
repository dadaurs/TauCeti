/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic

import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# The last vertex of an inner horn is right anodyne

For `0 < k < n` the inclusion of the vertex `n` in the horn `Λ[n, k]` is right anodyne
(`SSet.rightAnodyneExtensions_const_horn_last`). Indeed, let `A` be the union of the faces of
`Λ[n, k]` which contain the vertex `n`. The contraction of `Δ[n]` onto its last vertex preserves
`A`, and `Λ[n, k]` is obtained from `A` by attaching the face opposite to `n` along its horn
`Λ[n - 1, k]`, which is right anodyne since `0 < k`.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

/-- The union of the faces of `Λ[m + 1, k]` which contain the last vertex. -/
private def hornStar (m : ℕ) (k : Fin (m + 2)) : (Δ[m + 1] : SSet.{u}).Subcomplex where
  obj d := {x | ∃ j, j ≠ k ∧ j ≠ Fin.last (m + 1) ∧
    j ∉ Set.range (stdSimplex.objEquiv x).toOrderHom}
  map {d e} f := by
    rintro x ⟨j, hj, hj', hx⟩
    refine ⟨j, hj, hj', ?_⟩
    rintro ⟨i, hi⟩
    exact hx ⟨f.unop.toOrderHom i, hi⟩

/-- The inclusion of the last vertex in an inner horn. -/
theorem rightAnodyneExtensions_const_horn_last {m : ℕ} (k : Fin (m + 2)) (hk : 0 < k)
    (hk' : k < Fin.last (m + 1)) (v : (Λ[m + 1, k] : SSet.{u}) _⦋0⦌)
    (hv : v.val = stdSimplex.obj₀Equiv.symm (Fin.last (m + 1))) :
    rightAnodyneExtensions (const v : Δ[0] ⟶ (Λ[m + 1, k] : SSet.{u})) := by
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hk'.ne
  obtain _ | m := m
  · fin_cases k
    exact absurd hk (by simp)
  let A := hornStar.{u} (m + 1) k.castSucc
  have hA : A ≤ Λ[m + 2, k.castSucc] := by
    rintro ⟨⟨d⟩⟩ x ⟨j, hj, -, hx⟩
    exact (mem_horn_iff_notMem_range _ _).2 ⟨j, hj, hx⟩
  let F : (Δ[m + 2] : SSet.{u}).Subcomplex :=
    Subcomplex.range (stdSimplex.δ (Fin.last (m + 2)))
  -- The horn is the union of `A` and the last face.
  have hF {d : ℕ} (x : Δ[m + 2] _⦋d⦌) : x ∈ F.obj (op ⦋d⦌) ↔ Fin.last (m + 2) ∉ Set.range x := by
    rw [show F = _ from stdSimplex.range_δ _, stdSimplex.mem_face_iff]
    simp
  have hmem {d : ℕ} (x : Δ[m + 2] _⦋d⦌) : x ∈ A.obj (op ⦋d⦌) ↔
      ∃ j, j ≠ k.castSucc ∧ j ≠ Fin.last (m + 2) ∧ j ∉ Set.range x := Iff.rfl
  have hAF : A ⊔ F = Λ[m + 2, k.castSucc] := by
    ext ⟨⟨d⟩⟩ x
    rw [mem_horn_iff_notMem_range]
    change x ∈ A.obj _ ∨ x ∈ F.obj _ ↔ _
    rw [hF, hmem]
    constructor
    · rintro (⟨j, hj, -, hx⟩ | hx)
      · exact ⟨j, hj, hx⟩
      · exact ⟨_, hk'.ne', hx⟩
    · rintro ⟨j, hj, hx⟩
      by_cases h : j = Fin.last (m + 2)
      · exact .inr (h ▸ hx)
      · exact .inl ⟨j, hj, h, hx⟩
  -- The intersection is the corresponding horn of the last face.
  have hAF' : A ⊓ F = Subcomplex.range (Λ[m + 1, k].ι ≫ stdSimplex.δ (Fin.last (m + 2))) := by
    have hδ {d : ℕ} (y : Δ[m + 1] _⦋d⦌) (i : Fin (d + 1)) :
        (stdSimplex.δ (Fin.last (m + 2))).app (op ⦋d⦌) y i = (y i).castSucc :=
      Fin.succAbove_last_apply _
    have hy {d : ℕ} (y : Δ[m + 1] _⦋d⦌) :
        (stdSimplex.δ (Fin.last (m + 2))).app (op ⦋d⦌) y ∈ A.obj (op ⦋d⦌) ↔
          y ∈ (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) := by
      rw [hmem, mem_horn_iff_notMem_range]
      constructor
      · rintro ⟨j, hj, hj', hx⟩
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hj'
        exact ⟨j, fun h ↦ hj (congrArg _ h), fun ⟨i, hi⟩ ↦ hx ⟨i, (hδ y i).trans (congrArg _ hi)⟩⟩
      · rintro ⟨j, hj, hx⟩
        exact ⟨j.castSucc, fun h ↦ hj (Fin.castSucc_injective _ h), (Fin.castSucc_lt_last j).ne,
          fun ⟨i, hi⟩ ↦ hx ⟨i, Fin.castSucc_injective _ ((hδ y i).symm.trans hi)⟩⟩
    ext ⟨⟨d⟩⟩ x
    constructor
    · rintro ⟨hx, y, rfl⟩
      exact ⟨⟨y, (hy y).1 hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(hy y.val).2 y.property, y.val, rfl⟩
  -- The vertex is right anodyne in `A`.
  have h₁ : ∃ w : (A : SSet.{u}) _⦋0⦌, w.val = v.val ∧
      rightAnodyneExtensions (const w : Δ[0] ⟶ (A : SSet.{u})) := by
    have hw : stdSimplex.obj₀Equiv.symm (Fin.last (m + 2)) ∈ A.obj (op ⦋0⦌) := by
      refine (hmem _).2 ⟨0, ?_, ?_, ?_⟩
      · exact (Fin.ne_of_gt hk).symm
      · exact (Fin.last_pos).ne
      · rintro ⟨i, hi⟩
        exact (Fin.last_pos (n := m + 1)).ne hi.symm
    have hr : Subcomplex.range (A.ι ▷ Δ[1] ≫ (stdSimplex.contractionLast.{u} (m + 2)).h) ≤ A := by
      rintro ⟨⟨d⟩⟩ _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
      obtain ⟨j, hj, hj', hx⟩ := (hmem x).1 hx
      refine (hmem _).2 ⟨j, hj, hj', ?_⟩
      rintro ⟨i, hi⟩
      have := (stdSimplex.contractionLast_h_app_apply x t i).symm.trans hi
      split_ifs at this
      · exact hx ⟨i, this⟩
      · exact hj' this.symm
    refine ⟨⟨_, hw⟩, hv.symm, rightAnodyneExtensions_of_homotopy
      (r := stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (.mk' (Subcomplex.lift _ hr) ?_ ?_) ?_⟩
    · rw [← cancel_mono A.ι]
      simp
    · rw [← cancel_mono A.ι]
      simp
    · have h : (const (⟨_, hw⟩ : (A : SSet.{u}) _⦋0⦌) : Δ[0] ⟶ _) ▷ Δ[1] ≫ A.ι ▷ Δ[1] =
          lift (const (stdSimplex.obj₀Equiv.symm (Fin.last (m + 2)))) (snd _ _) := by
        ext : 1 <;> simp [← comp_whiskerRight]
      rw [← cancel_mono A.ι, Homotopy.mk'_h, Category.assoc, Subcomplex.lift_ι,
        reassoc_of% h, stdSimplex.lift_const_last_contractionLast_h]
      simp
  have h₂ : rightAnodyneExtensions (Subcomplex.homOfLE (inf_le_right : A ⊓ F ≤ F)) :=
    (Subcomplex.morphismProperty_iff_homOfLE_of_range_eq _ _ _ _ hAF'.symm rfl).1
      (.horn_ι (by simpa using hk))
  have h₃ : rightAnodyneExtensions (Subcomplex.homOfLE hA) := by
    have po := Subcomplex.BicartSq.isPushout (A₁ := A ⊓ F) (A₂ := F) (A₃ := A)
      (A₄ := Λ[m + 2, k.castSucc]) ⟨by rw [sup_comm, hAF], by rw [inf_comm]⟩
    exact rightAnodyneExtensions.of_isPushout po.flip h₂
  obtain ⟨w, hw, hw'⟩ := h₁
  have : (const v : Δ[0] ⟶ (Λ[m + 2, k.castSucc] : SSet.{u})) =
      const w ≫ Subcomplex.homOfLE hA := by
    rw [const_comp]
    exact congrArg const (Subtype.ext hw.symm)
  rw [this]
  exact rightAnodyneExtensions.comp_mem _ _ hw' h₃

end SSet
