/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PastingExistence
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.OfBaseChange

/-!
# Base changes of an edge

An edge `f'` of a simplicial set is a base change of `f` along `g` if there is a pullback square
with `f` and `g` as the edges into the last vertex and `f'` as the edge opposite to `f`
(`SSet.IsBaseChange`). In a quasicategory base changes compose, and two base changes of `f` along
`g` differ by an equivalence.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

variable {C : SSet.{u}}

/-- `f'` is the edge opposite to `f` in a pullback square on `f` and `g`. -/
@[expose] def IsBaseChange (f g f' : C _⦋1⦌) : Prop :=
  ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ∧ (square.edgeFst σ 1).edge = f ∧
    (square.edgeSnd σ 1).edge = g ∧ (square.edgeFst σ 0).edge = f'

lemma IsPullbackSquare.isBaseChange {σ : Δ[1] ⊗ Δ[1] ⟶ C} (h : IsPullbackSquare σ) :
    IsBaseChange (square.edgeFst σ 1).edge (square.edgeSnd σ 1).edge (square.edgeFst σ 0).edge :=
  ⟨σ, h, rfl, rfl, rfl⟩

namespace IsBaseChange

variable [Quasicategory C] {f f' f'' g : C _⦋1⦌}

/-- **Base changes compose.** -/
theorem comp {x y z : C _⦋0⦌} {g₁ : C.Edge x y} {g₂ : C.Edge y z} {g : C.Edge x z}
    (c : Edge.CompStruct g₁ g₂ g) (h₂ : IsBaseChange f g₂.edge f')
    (h₁ : IsBaseChange f' g₁.edge f'') : IsBaseChange f g.edge f'' := by
  obtain ⟨σ, hσ, e₁, e₂, e₃⟩ := h₁
  obtain ⟨τ, hτ, e₁', e₂', e₃'⟩ := h₂
  obtain ⟨p, hp₂, hp₀, hp⟩ := rectangle.exists_of_squares_of_compStruct 1 ((β_ _ _).hom ≫ σ)
    ((β_ _ _).hom ≫ τ) (by rw [square.edgeSnd_flip_edge, square.edgeSnd_flip_edge, e₁, e₃'])
    (by rw [square.edgeFst_flip_edge, e₂]) (by rw [square.edgeFst_flip_edge, e₂']) c
  refine ⟨(β_ _ _).hom ≫ rectangle.face 1 ≫ p, ?_, ?_, ?_, ?_⟩
  · rw [square.isPullbackSquare_flip_iff]
    exact (rectangle.isPullbackSquare_paste_horiz_iff p
      (by rwa [hp₀, square.isPullbackSquare_flip_iff])).1
        (by rwa [hp₂, square.isPullbackSquare_flip_iff])
  · rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_one_edge, hp₀,
      square.edgeSnd_flip_edge, e₁']
  · rw [square.edgeSnd_flip_edge, rectangle.edgeFst_face_edge, hp, c.d₁]
  · rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_zero_edge, hp₂,
      square.edgeSnd_flip_edge, e₃]

omit [Quasicategory C] in
/-- Two base changes of an edge along the same edge differ by an equivalence. -/
theorem exists_isEquivalence (h : IsBaseChange f g f') (h' : IsBaseChange f g f'') :
    ∃ (x y z : C _⦋0⦌) (e : C.Edge x y) (p : C.Edge y z) (p' : C.Edge x z), e.IsEquivalence ∧
      p.edge = f' ∧ p'.edge = f'' ∧ Nonempty (Edge.CompStruct e p p') := by
  obtain ⟨σ, hσ, e₁, e₂, e₃⟩ := h
  obtain ⟨τ, hτ, e₁', e₂', e₃'⟩ := h'
  obtain ⟨e, he, hc, -⟩ := hσ.exists_isEquivalence hτ (e₁'.trans e₁.symm) (e₂'.trans e₂.symm)
    (u := (square.edgeFst τ 0).ofEq rfl
      (by rw [← (square.edgeSnd τ 1).src_eq, e₂', ← e₂, (square.edgeSnd σ 1).src_eq]))
    (u' := (square.edgeSnd τ 0).ofEq rfl
      (by rw [← (square.edgeFst τ 1).src_eq, e₁', ← e₁, (square.edgeFst σ 1).src_eq]))
    (p := square.edgeFst σ 0) (p' := square.edgeSnd σ 0) rfl rfl rfl rfl
  exact ⟨_, _, _, e, _, _, he, e₃, e₃', hc⟩

lemma isEquivalence_of_isBaseChange (h : IsBaseChange f g f') (h' : IsBaseChange f g f'')
    (hf : (Edge.mk' f').IsEquivalence) : (Edge.mk' f'').IsEquivalence := by
  obtain ⟨x, y, z, e, p, p', he, rfl, rfl, ⟨c⟩⟩ := h.exists_isEquivalence h'
  exact (Edge.isEquivalence_mk'_edge_iff _).2
    (c.isEquivalence₀₂ he ((Edge.isEquivalence_mk'_edge_iff _).1 hf))

/-- A base change of an equivalence is an equivalence. -/
lemma isEquivalence (h : IsBaseChange f g f') (hf : (Edge.mk' f).IsEquivalence) :
    (Edge.mk' f').IsEquivalence := by
  obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h
  exact (Edge.edge_mem_core_iff (Edge.mk' _)).1
    (isGeometricSetup_core.mem_of_isPullbackSquare hσ ((Edge.edge_mem_core_iff (Edge.mk' _)).2 hf))

end IsBaseChange

end SSet
