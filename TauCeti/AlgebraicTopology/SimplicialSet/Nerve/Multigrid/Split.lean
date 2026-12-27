/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Products.Associator
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Equifibered

/-!
# Splitting off directions of a cartesian multigrid

A functor from the multi-indices in the directions `Option κ` to `C` is the same as a functor
`G : [n] × MultiIndex L n ⥤ C`. It is a cartesian multigrid if and only if each `G (a, -)` is a
cartesian multigrid and each transformation `G (a, -) ⟶ G (a', -)` has components in the first
class and pullback squares as naturality squares.

Splitting off two directions gives functors `G : ([n] × [n]) × MultiIndex L n ⥤ C`. The condition is
then that each `G ((a, b), -)` is a cartesian multigrid, that the transformations in the first two
directions have components in the first two classes and pullback squares as naturality squares, and
that the squares in the first two directions are pullback squares.

## Main declarations

* `TauCeti.isCartesianMultigrid_split_comp_iff`: the characterization for one direction.
* `TauCeti.isCartesianMultigrid_split₂_comp_iff`: the characterization for two directions.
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

/-- Split off the coordinates in the first two directions. -/
@[expose]
def MultiIndex.split₂ (L : Set κ) (n : ℕ) :
    MultiIndex (some '' (some '' L)) n ⥤ (Fin (n + 1) × Fin (n + 1)) × MultiIndex L n :=
  MultiIndex.split (some '' L) n ⋙ (𝟭 _).prod (MultiIndex.split L n) ⋙
    CategoryTheory.prod.inverseAssociator _ _ _

/-- Add two coordinates in new directions, which are not reversed. -/
@[expose]
def MultiIndex.cons₂ (L : Set κ) (n : ℕ) :
    (Fin (n + 1) × Fin (n + 1)) × MultiIndex L n ⥤ MultiIndex (some '' (some '' L)) n :=
  CategoryTheory.prod.associator _ _ _ ⋙ (𝟭 _).prod (MultiIndex.cons L n) ⋙
    MultiIndex.cons (some '' L) n

@[simp]
lemma MultiIndex.cons₂_comp_split₂ : MultiIndex.cons₂ L n ⋙ MultiIndex.split₂ L n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    Prod.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) (Subsingleton.elim _ _)

@[simp]
lemma MultiIndex.split₂_comp_cons₂ : MultiIndex.split₂ L n ⋙ MultiIndex.cons₂ L n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ funext fun i ↦ by rcases i with _ | _ | _ <;> rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- **Splitting off two directions.** A functor `G : ([n] × [n]) × MultiIndex L n ⥤ C` is a
cartesian multigrid if and only if each `G ((a, b), -)` is a cartesian multigrid, the
transformations in the first two directions have components in the first two classes and pullback
squares as naturality squares, and the squares in the first two directions are pullback squares. -/
lemma isCartesianMultigrid_split₂_comp_iff [Finite κ] {E₁ E₂ : MorphismProperty C}
    (G : (Fin (n + 1) × Fin (n + 1)) × MultiIndex L n ⥤ C) :
    IsCartesianMultigrid (fun i ↦ i.elim E₁ fun j ↦ j.elim E₂ E) (MultiIndex.split₂ L n ⋙ G) ↔
      (∀ c, IsCartesianMultigrid E ((Functor.curry.obj G).obj c)) ∧
      (∀ ⦃a a' : Fin (n + 1)⦄ (f : a ⟶ a') (b : Fin (n + 1)), E₁.equifibered _
        ((Functor.curry.obj G).map (X := (a, b)) (Y := (a', b)) (f, 𝟙 b))) ∧
      (∀ (a : Fin (n + 1)) ⦃b b' : Fin (n + 1)⦄ (g : b ⟶ b'), E₂.equifibered _
        ((Functor.curry.obj G).map (X := (a, b)) (Y := (a, b')) (𝟙 a, g))) ∧
      ∀ ⦃a a' b b' : Fin (n + 1)⦄ (f : a ⟶ a') (g : b ⟶ b') (z : MultiIndex L n),
        IsPullback (((Functor.curry.obj G).map (X := (a, b)) (Y := (a, b')) (𝟙 a, g)).app z)
          (((Functor.curry.obj G).map (X := (a, b)) (Y := (a', b)) (f, 𝟙 b)).app z)
          (((Functor.curry.obj G).map (X := (a, b')) (Y := (a', b')) (f, 𝟙 b')).app z)
          (((Functor.curry.obj G).map (X := (a', b)) (Y := (a', b')) (𝟙 a', g)).app z) := by
  let G₁ : Fin (n + 1) × MultiIndex (some '' L) n ⥤ C :=
    (𝟭 _).prod (MultiIndex.split L n) ⋙ CategoryTheory.prod.inverseAssociator _ _ _ ⋙ G
  let G₂ (a : Fin (n + 1)) : Fin (n + 1) × MultiIndex L n ⥤ C :=
    Prod.sectR a _ ⋙ CategoryTheory.prod.inverseAssociator _ _ _ ⋙ G
  have h₁ := isCartesianMultigrid_split_comp_iff (E₀ := E₁) (E := fun j ↦ j.elim E₂ E) G₁
  have h₂ (a : Fin (n + 1)) := isCartesianMultigrid_split_comp_iff (E₀ := E₂) (E := E) (G₂ a)
  refine h₁.trans ⟨fun ⟨hG, hG'⟩ ↦ ?_, fun ⟨hG, hG₁, hG₂, hG₁₂⟩ ↦ ⟨fun a ↦ ?_, fun a a' f ↦ ?_⟩⟩
  · refine ⟨fun c ↦ ((h₂ c.1).mp (hG c.1)).1 c.2, fun a a' f b ↦ ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩,
      fun a b b' g ↦ ((h₂ a).mp (hG a)).2 g, fun a a' b b' f g z ↦ ?_⟩
    · exact (hG' f).1 ((MultiIndex.cons L n).map (X := (b, x)) (Y := (b, y)) (𝟙 b, h))
    · exact (hG' f).2 ((MultiIndex.cons L n).obj (b, x))
    · exact (hG' f).1 ((MultiIndex.cons L n).map (X := (b, z)) (Y := (b', z)) (g, 𝟙 z))
  · exact (h₂ a).mpr ⟨fun b ↦ hG (a, b), fun b b' g ↦ hG₂ a g⟩
  · refine ⟨equifibered_of_step _ fun k x y h hxy ↦ ?_, fun x ↦ (hG₁ f _).2 _⟩
    obtain ⟨⟨b, x⟩, rfl⟩ := exists_cons x
    obtain ⟨⟨b', y⟩, rfl⟩ := exists_cons y
    obtain _ | k := k
    · obtain rfl : x = y := funext fun l ↦ hxy (some l) nofun
      exact hG₁₂ f ((MultiIndex.split L n).map (homOfLE h)).1 x
    · obtain rfl : b = b' := hxy none nofun
      exact (hG₁ f b).1 ((MultiIndex.split L n).map (homOfLE h)).2

end TauCeti
