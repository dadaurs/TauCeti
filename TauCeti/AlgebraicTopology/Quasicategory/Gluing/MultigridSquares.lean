/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Multinerve
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PosetSquare

/-!
# Squares in a cartesian multigrid

A cartesian multigrid sends the squares in two different directions to pullback squares. By pasting,
it sends every square to a pullback square one of whose directions changes a single coordinate
which the other direction leaves fixed (`SSet.IsCartesianMultigrid.isPullbackSquare_of_eq`).
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory CategoryTheory.nerve
  TauCeti

namespace CategoryTheory.nerve

open SSet

variable {C : SSet.{u}} [Quasicategory C] {P : Type u} [Preorder P] (F : nerve P ⟶ C)

/-- Pasting of squares in the image of the nerve of a preorder. -/
lemma isPullbackSquare_square_trans {x₀ x₁ x₂ y₀ y₁ y₂ : P} (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁)
    (h₂ : x₂ ≤ y₂) (hx : x₀ ≤ x₁) (hx' : x₁ ≤ x₂) (hy : y₀ ≤ y₁) (hy' : y₁ ≤ y₂)
    (h : IsPullbackSquare (square hx h₀ h₁ hy ≫ F))
    (h' : IsPullbackSquare (square hx' h₁ h₂ hy' ≫ F)) :
    IsPullbackSquare (square (hx.trans hx') h₀ h₂ (hy.trans hy') ≫ F) := by
  let g (k : Fin 3) (l : Fin 2) : P := ![![x₀, y₀], ![x₁, y₁], ![x₂, y₂]] k l
  have hg {k k' : Fin 3} {l l' : Fin 2} (hk : k ≤ k') (hl : l ≤ l') : g k l ≤ g k' l' := by
    have h₁' (l : Fin 2) : Monotone (g · l) := by
      rw [Fin.monotone_iff_le_succ]
      intro k
      fin_cases k <;> fin_cases l <;> assumption
    have h₂' : Monotone (g k') := by
      rw [Fin.monotone_iff_le_succ]
      intro l
      fin_cases l
      fin_cases k' <;> assumption
    exact (h₁' l hk).trans (h₂' hl)
  let G : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ nerve P := homOfVertex (fun x ↦ g (x.1 0) (x.2 0))
    fun x y e ↦ hg (le_of_edge_stdSimplex (e.map (fst Δ[2] Δ[1])))
      (le_of_edge_stdSimplex (e.map (snd Δ[2] Δ[1])))
  have hG (i : Fin 3) (a b : Fin 2) : nerveEquiv (square.vertex (rectangle.face i ≫ G) a b) =
      g (i.succAbove a) b := by
    rw [square.vertex_comp, nerveEquiv_homOfVertex_app, rectangle.face_def, square.vertex_def]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl
  have hG' (i : Fin 3) {a b c d : P} (h₁ h₂ h₃ h₄) (h₀₀ : g (i.succAbove 0) 0 = a)
      (h₁₀ : g (i.succAbove 1) 0 = b) (h₀₁ : g (i.succAbove 0) 1 = c)
      (h₁₁ : g (i.succAbove 1) 1 = d) : rectangle.face i ≫ G = square h₁ h₂ h₃ h₄ :=
    eq_square _ _ _ _ ((hG ..).trans h₀₀) ((hG ..).trans h₁₀) ((hG ..).trans h₀₁)
      ((hG ..).trans h₁₁)
  have key := rectangle.isPullbackSquare_paste_horiz_iff (G ≫ F)
    (by rw [← Category.assoc, hG' 0 hx' h₁ h₂ hy' rfl rfl rfl rfl]; exact h')
  rw [← Category.assoc, ← Category.assoc, hG' 2 hx h₀ h₁ hy rfl rfl rfl rfl,
    hG' 1 (hx.trans hx') h₀ h₂ (hy.trans hy') rfl rfl rfl rfl] at key
  exact key.1 h

end CategoryTheory.nerve

namespace SSet.IsCartesianMultigrid

variable {C : SSet.{u}} [Quasicategory C] {ι : Type u} [Finite ι] {L : Set ι} {n : ℕ}
  {E : ι → Set (C _⦋1⦌)} {F : nerve (MultiIndex L n) ⟶ C}

/-- A cartesian multigrid sends a square to a pullback square if one of its directions changes only
the coordinate `i` and the other one fixes this coordinate. -/
theorem isPullbackSquare_of_eq (hF : IsCartesianMultigrid E F) {i : ι} (hi : i ∉ L)
    {w x y z : MultiIndex L n} (hwx : w ≤ x) (hwy : w ≤ y) (hxz : x ≤ z) (hyz : y ≤ z)
    (h₁ : ∀ j ≠ i, w j = x j) (h₂ : ∀ j ≠ i, y j = z j) (h₃ : w i = y i) (h₄ : x i = z i) :
    IsPullbackSquare (square hwx hwy hxz hyz ≫ F) := by
  classical
  let u (v : MultiIndex L n) (a : Fin (n + 1)) : MultiIndex L n := fun j ↦ if j = i then a else v j
  have hi' (v : MultiIndex L n) (a : Fin (n + 1)) : u v a i = a := ite_eq_left rfl
  have hu₀ (v : MultiIndex L n) (a : Fin (n + 1)) {j : ι} (hj : j ≠ i) : u v a j = v j :=
    ite_eq_right hj
  have hu (v : MultiIndex L n) {a b : Fin (n + 1)} (hab : a ≤ b) : u v a ≤ u v b := fun j ↦ by
    by_cases hj : j = i
    · rw [hj, hi', hi']
      exact ⟨fun _ ↦ hab, fun h ↦ (hi h).elim⟩
    · rw [hu₀ _ _ hj, hu₀ _ _ hj]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hu' {v v' : MultiIndex L n} (h : v ≤ v') (a : Fin (n + 1)) : u v a ≤ u v' a := fun j ↦ by
    by_cases hj : j = i
    · rw [hj, hi', hi']
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · rw [hu₀ _ _ hj, hu₀ _ _ hj]
      exact h j
  have key {v v' : MultiIndex L n} (h : v ≤ v') : ∀ {a b : Fin (n + 1)} (hab : a ≤ b),
      IsPullbackSquare (square (hu' h a) (hu v hab) (hu v' hab) (hu' h b) ≫ F) := by
    refine MultiIndex.le_induction (R := fun v v' h ↦ ∀ {a b : Fin (n + 1)} (hab : a ≤ b),
      IsPullbackSquare (square (hu' h a) (hu v hab) (hu v' hab) (hu' h b) ≫ F))
      (fun x y z hxy hyz h h' a b hab ↦ ?_) (fun x a b hab ↦ ?_) (fun j x y hxy h a b hab ↦ ?_) h
    · exact isPullbackSquare_square_trans F _ _ _ _ _ _ _ (h hab) (h' hab)
    · exact isPullbackSquare_square_self F _
    · by_cases hj : j = i
      · subst hj
        have hxy' (a : Fin (n + 1)) : u x a = u y a := funext fun l ↦ by
          by_cases hl : l = j
          · rw [hl, hi', hi']
          · rw [hu₀ _ _ hl, hu₀ _ _ hl, h l hl]
        have (x' y' : MultiIndex L n) (h : u x a = x') (h' : u x b = y') (h₁ h₂ h₃ h₄) :
            IsPullbackSquare (square (d := u x a) (b := u x b) (a := x') (c := y')
              h₁ h₂ h₃ h₄ ≫ F) := by
          subst h h'
          exact isPullbackSquare_square_self F _
        exact this _ _ (hxy' a) (hxy' b) _ _ _ _
      · refine hF.isPullbackSquare hj _ _ _ _ ?_ ?_ ?_ ?_ <;> intro l hl
        · by_cases hl' : l = i
          · rw [hl', hi', hi']
          · rw [hu₀ _ _ hl', hu₀ _ _ hl', h l hl]
        · rw [hu₀ _ _ hl, hu₀ _ _ hl]
        · rw [hu₀ _ _ hl, hu₀ _ _ hl]
        · by_cases hl' : l = i
          · rw [hl', hi', hi']
          · rw [hu₀ _ _ hl', hu₀ _ _ hl', h l hl]
  rw [isPullbackSquare_square_comm]
  have he {v v' : MultiIndex L n} {a : Fin (n + 1)} (h : ∀ j ≠ i, v j = v' j) (h' : a = v' i) :
      u v a = v' := funext fun j ↦ by
    by_cases hj : j = i
    · rw [hj, hi', h']
    · rw [hu₀ _ _ hj, h j hj]
  have hwx' : w i ≤ x i := (hwx i).1 hi
  have := key hwy hwx'
  convert! this using 2
  refine (eq_square _ _ _ _ ?_ ?_ ?_ ?_) <;> rw [nerveEquiv_vertex_square]
  exacts [(he (fun _ _ ↦ rfl) rfl).symm, (he (fun _ _ ↦ rfl) h₃).symm, (he h₁ rfl).symm,
    (he h₂ h₄).symm]

end SSet.IsCartesianMultigrid
