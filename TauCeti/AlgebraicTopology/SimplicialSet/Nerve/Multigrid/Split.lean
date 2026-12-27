/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Equifibered

/-!
# Splitting off one direction of a cartesian multigrid

A functor from the multi-indices in the directions `Option κ` to `C` is the same as a functor
`G : [n] × MultiIndex L n ⥤ C`. It is a cartesian multigrid if and only if each `G (a, -)` is a
cartesian multigrid and each transformation `G (a, -) ⟶ G (a', -)` has components in the first
class and pullback squares as naturality squares.

## Main declarations

* `TauCeti.isCartesianMultigrid_split_comp_iff`: this characterization.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti

variable {C : Type*} [Category* C] {κ : Type} {L : Set κ} {n : ℕ}

private lemma exists_cons (x : MultiIndex (some '' L) n) :
    ∃ p, (MultiIndex.cons L n).obj p = x :=
  ⟨(MultiIndex.split L n).obj x, funext fun i ↦ by cases i <;> rfl⟩

variable {E₀ : MorphismProperty C} {E : κ → MorphismProperty C}

/-- The naturality squares of the transformation between two slices of a cartesian multigrid are
pullback squares: it suffices to check this in each direction. -/
lemma equifibered_of_step {J : Set κ} [Finite κ] {F G : MultiIndex J n ⥤ C} (α : F ⟶ G)
    (h : ∀ (k : κ) (x y : MultiIndex J n) (hxy : x ≤ y), (∀ j ≠ k, x j = y j) →
      IsPullback (F.map (homOfLE hxy)) (α.app x) (α.app y) (G.map (homOfLE hxy))) :
    NatTrans.Equifibered α := by
  intro x y f
  refine MultiIndex.le_induction (R := fun x y hxy ↦
    IsPullback (F.map (homOfLE hxy)) (α.app x) (α.app y) (G.map (homOfLE hxy)))
    (fun x y z hxy hyz h₁ h₂ ↦ ?_) (fun x ↦ ?_) h (leOfHom f)
  · have := h₁.paste_horiz h₂
    rwa [← F.map_comp, ← G.map_comp] at this
  · have (H : MultiIndex J n ⥤ C) : H.map (homOfLE (le_refl x)) = 𝟙 _ := H.map_id x
    rw [this, this]
    exact IsPullback.id_horiz _

/-- **Splitting off one direction.** A functor `G : [n] × MultiIndex L n ⥤ C` is a cartesian
multigrid if and only if each `G (a, -)` is a cartesian multigrid and each transformation
`G (a, -) ⟶ G (a', -)` has components in the first class and pullback squares as naturality
squares. -/
lemma isCartesianMultigrid_split_comp_iff [Finite κ] (G : Fin (n + 1) × MultiIndex L n ⥤ C) :
    IsCartesianMultigrid (fun i ↦ i.elim E₀ E) (MultiIndex.split L n ⋙ G) ↔
      (∀ a, IsCartesianMultigrid E ((Functor.curry.obj G).obj a)) ∧
        ∀ ⦃a a' : Fin (n + 1)⦄ (f : a ⟶ a'), E₀.equifibered _ ((Functor.curry.obj G).map f) := by
  have le (a : Fin (n + 1)) {x y : MultiIndex L n} (h : x ≤ y) :
      (MultiIndex.cons L n).obj (a, x) ≤ (MultiIndex.cons L n).obj (a, y) :=
    ((MultiIndex.cons L n).map (Y := (a, y)) (𝟙 a, homOfLE h)).le
  have le' {a a' : Fin (n + 1)} (h : a ≤ a') (x : MultiIndex L n) :
      (MultiIndex.cons L n).obj (a, x) ≤ (MultiIndex.cons L n).obj (a', x) :=
    ((MultiIndex.cons L n).map (Y := (a', x)) (homOfLE h, 𝟙 x)).le
  have eq {a a' : Fin (n + 1)} {k : κ} {x y : MultiIndex L n} (ha : a = a')
      (h : ∀ j ≠ k, x j = y j) : ∀ j ≠ some k,
      (MultiIndex.cons L n).obj (a, x) j = (MultiIndex.cons L n).obj (a', y) j := by
    rintro (_ | j) hj
    exacts [ha, h j fun h' ↦ hj (congrArg some h')]
  have eq' {a a' : Fin (n + 1)} (x : MultiIndex L n) : ∀ j ≠ none,
      (MultiIndex.cons L n).obj (a, x) j = (MultiIndex.cons L n).obj (a', x) j := by
    rintro (_ | j) hj
    exacts [absurd rfl hj, rfl]
  constructor
  · refine fun hF ↦ ⟨fun a ↦ ⟨fun k x y h hxy ↦ ?_, fun i j hij w x y z hwx hwy hxz hyz h₁ h₂ h₃ h₄
      ↦ ?_⟩, fun a a' f ↦ ⟨equifibered_of_step _ fun k x y h hxy ↦ ?_, fun x ↦ ?_⟩⟩
    · exact hF.mem (some k) (le a h) (eq rfl hxy)
    · exact hF.isPullback (i := some i) (j := some j) (by simpa using hij) (le a hwx) (le a hwy)
        (le a hxz) (le a hyz) (eq rfl h₁) (eq rfl h₂) (eq rfl h₃) (eq rfl h₄)
    · exact hF.isPullback (i := some k) (j := none) nofun (le a h) (le' f.le x) (le' f.le y)
        (le a' h) (eq rfl hxy) (eq' x) (eq' y) (eq rfl hxy)
    · exact hF.mem none (le' f.le x) (eq' x)
  · rintro ⟨hG, hG'⟩
    have pb {k : κ} {w x y z : MultiIndex (some '' L) n} (hwx : w ≤ x) (hwy : w ≤ y)
        (hxz : x ≤ z) (hyz : y ≤ z) (h₁ : ∀ l ≠ none, w l = x l) (h₂ : ∀ l ≠ some k, w l = y l)
        (h₃ : ∀ l ≠ some k, x l = z l) (h₄ : ∀ l ≠ none, y l = z l) :
        IsPullback ((MultiIndex.split L n ⋙ G).map (homOfLE hwx))
          ((MultiIndex.split L n ⋙ G).map (homOfLE hwy))
          ((MultiIndex.split L n ⋙ G).map (homOfLE hxz))
          ((MultiIndex.split L n ⋙ G).map (homOfLE hyz)) := by
      obtain ⟨⟨a, w⟩, rfl⟩ := exists_cons w
      obtain ⟨⟨a', x⟩, rfl⟩ := exists_cons x
      obtain ⟨⟨b, y⟩, rfl⟩ := exists_cons y
      obtain ⟨⟨b', z⟩, rfl⟩ := exists_cons z
      obtain rfl : w = x := funext fun l ↦ h₁ (some l) nofun
      obtain rfl : y = z := funext fun l ↦ h₄ (some l) nofun
      obtain rfl : a = b := h₂ none nofun
      obtain rfl : a' = b' := h₃ none nofun
      have hf : a ≤ a' := (hwx none).1 (by simp)
      exact ((hG' (homOfLE hf)).1 ((MultiIndex.split L n).map (homOfLE hwy)).2).flip
    refine ⟨fun i x y h hxy ↦ ?_, fun i j hij w x y z hwx hwy hxz hyz h₁ h₂ h₃ h₄ ↦ ?_⟩
    · obtain ⟨⟨a, x⟩, rfl⟩ := exists_cons x
      obtain ⟨⟨a', y⟩, rfl⟩ := exists_cons y
      obtain _ | k := i
      · obtain rfl : x = y := funext fun l ↦ hxy (some l) nofun
        exact (hG' (homOfLE ((h none).1 (by simp)))).2 x
      · obtain rfl : a = a' := hxy none nofun
        exact (hG a).mem k ((MultiIndex.split L n).map (homOfLE h)).2.le
          fun j hj ↦ hxy (some j) (by simpa using hj)
    · obtain _ | i := i
      · obtain _ | j := j
        · exact absurd rfl hij
        · exact pb hwx hwy hxz hyz h₁ h₂ h₃ h₄
      · obtain _ | j := j
        · exact (pb hwy hwx hyz hxz h₂ h₁ h₄ h₃).flip
        · obtain ⟨⟨a, w⟩, rfl⟩ := exists_cons w
          obtain ⟨⟨a', x⟩, rfl⟩ := exists_cons x
          obtain ⟨⟨b, y⟩, rfl⟩ := exists_cons y
          obtain ⟨⟨b', z⟩, rfl⟩ := exists_cons z
          obtain rfl : a = a' := h₁ none nofun
          obtain rfl : a = b := h₂ none nofun
          obtain rfl : a = b' := h₃ none nofun
          exact (hG a).isPullback (i := i) (j := j) (fun h ↦ hij (congrArg some h))
            ((MultiIndex.split L n).map (homOfLE hwx)).2.le
            ((MultiIndex.split L n).map (homOfLE hwy)).2.le
            ((MultiIndex.split L n).map (homOfLE hxz)).2.le
            ((MultiIndex.split L n).map (homOfLE hyz)).2.le
            (fun j hj ↦ h₁ (some j) (by simpa using hj))
            (fun j hj ↦ h₂ (some j) (by simpa using hj))
            (fun j hj ↦ h₃ (some j) (by simpa using hj))
            (fun j hj ↦ h₄ (some j) (by simpa using hj))

end TauCeti
