/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Inclusions of sieves are right fibrations

A subcomplex `U` of `X` which contains every simplex whose last vertex lies in `U` is a sieve, and
its inclusion is a right fibration (`SSet.Subcomplex.rightFibration_ι_of_last_mem`). For example the
face of `Δ[n]` on the vertices `0, …, s` is a sieve (`SSet.stdSimplex.initialFace`).
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

/-- The inclusion of a subcomplex which contains every simplex whose last vertex it contains is a
right fibration. -/
theorem Subcomplex.rightFibration_ι_of_last_mem {X : SSet.{u}} (U : X.Subcomplex)
    (h : ∀ (n : ℕ) (x : X _⦋n⦌), X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x ∈
      U.obj (op ⦋0⦌) → x ∈ U.obj (op ⦋n⦌)) : RightFibration U.ι := by
  rw [rightFibration_iff_hasLiftingProperty]
  intro n i hi
  obtain _ | n := n
  · fin_cases i
    exact absurd hi (lt_irrefl _)
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hv : stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) ∈ (Λ[n + 1, i] : Subcomplex _).obj
      (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨0, hi.ne, ?_⟩
    rintro ⟨j, hj⟩
    exact (Fin.last_pos (n := n)).ne hj.symm
  have hb : yonedaEquiv b ∈ U.obj (op ⦋n + 1⦌) := by
    refine h _ _ ?_
    have h₁ : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op (yonedaEquiv b) =
        b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :=
      (NatTrans.naturality_apply b _ _).symm.trans rfl
    have h₂ : b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) =
        (a.app _ ⟨_, hv⟩).val := congr($(sq.w).app _ ⟨_, hv⟩).symm
    rw [h₁, h₂]
    exact (a.app _ ⟨_, hv⟩).property
  have hr : Subcomplex.range b ≤ U := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact hb
  exact ⟨⟨{ l := Subcomplex.lift b hr
            fac_left := by
              rw [← cancel_mono U.ι, Category.assoc, Subcomplex.lift_ι, sq.w]
            fac_right := Subcomplex.lift_ι _ _ }⟩⟩

namespace stdSimplex

/-- The face of `Δ[n]` on the vertices up to `s`. -/
def initialFace {n : ℕ} (s : Fin (n + 1)) : (Δ[n] : SSet.{u}).Subcomplex := face (Finset.Iic s)

lemma mem_initialFace_iff {n : ℕ} (s : Fin (n + 1)) {d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    x ∈ (initialFace s).obj (op ⦋d⦌) ↔ x (Fin.last d) ≤ s := by
  rw [initialFace, mem_face_iff]
  simp only [Finset.mem_Iic]
  exact ⟨fun h ↦ h _, fun h i ↦ (stdSimplex.monotone_apply x (Fin.le_last i)).trans h⟩

instance {n : ℕ} (s : Fin (n + 1)) : RightFibration (initialFace.{u} s).ι :=
  Subcomplex.rightFibration_ι_of_last_mem _ fun d x hx ↦ by
    rw [mem_initialFace_iff] at hx ⊢
    exact hx

end stdSimplex

end SSet
