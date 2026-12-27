/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Image
public import Mathlib.Order.Fin.Basic

/-!
# Multi-indices with reversed directions

Let `ι` be a set of directions and `L` a subset of `ι`. The multi-indices `ι → {0, …, n}` form a
partially ordered set in which the directions in `L` are reversed: it is the product of the
linear orders `[n]` for the directions outside of `L` and of their opposites for those in `L`.
Diagrams of this shape are the simplices of the diagonals of multisimplicial sets in which the
directions in `L` are taken opposite.

If `ι` is finite, every relation between multi-indices is a composite of relations that change
only one coordinate. For the directions `Option κ`, a multi-index consists of one more coordinate
and a multi-index for `κ`.

## Main declarations

* `TauCeti.MultiIndex L n`: the partially ordered set of multi-indices.
* `TauCeti.MultiIndex.le_induction`: induction along changes of one coordinate.
* `TauCeti.MultiIndex.cons`, `TauCeti.MultiIndex.split`: adding and splitting off a direction.
* `TauCeti.MultiIndex.duplicate`: repeating the coordinate in the first direction.
-/

public section

open CategoryTheory

namespace TauCeti

/-- The multi-indices `ι → {0, …, n}`, ordered coordinatewise with the directions in `L`
reversed. -/
@[expose]
def MultiIndex {ι : Type*} (_L : Set ι) (n : ℕ) : Type _ := ι → Fin (n + 1)

namespace MultiIndex

variable {ι : Type*} {L : Set ι} {n m : ℕ}

instance : PartialOrder (MultiIndex L n) where
  le x y := ∀ i, (i ∉ L → x i ≤ y i) ∧ (i ∈ L → y i ≤ x i)
  le_refl x i := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  le_trans x y z h h' i :=
    ⟨fun hi ↦ ((h i).1 hi).trans ((h' i).1 hi), fun hi ↦ ((h' i).2 hi).trans ((h i).2 hi)⟩
  le_antisymm x y h h' := funext fun i ↦ by
    by_cases hi : i ∈ L
    · exact le_antisymm ((h' i).2 hi) ((h i).2 hi)
    · exact le_antisymm ((h i).1 hi) ((h' i).1 hi)

lemma le_iff {x y : MultiIndex L n} :
    x ≤ y ↔ ∀ i, (i ∉ L → x i ≤ y i) ∧ (i ∈ L → y i ≤ x i) := Iff.rfl

/-- The multi-indices have a largest element: it is `n` in the directions outside of `L` and `0` in
the reversed directions. -/
noncomputable instance : OrderTop (MultiIndex L n) where
  top i := by classical exact if i ∈ L then 0 else Fin.last n
  le_top x i := by
    constructor <;> intro hi
    · simpa [hi] using! Fin.le_last _
    · simp [hi]

/-- A monotone map `[m] → [n]` acts on multi-indices in all coordinates. -/
@[expose]
def map (L : Set ι) (θ : Fin (m + 1) →o Fin (n + 1)) : MultiIndex L m →o MultiIndex L n where
  toFun x i := θ (x i)
  monotone' _ _ h i := ⟨fun hi ↦ θ.monotone ((h i).1 hi), fun hi ↦ θ.monotone ((h i).2 hi)⟩

@[simp]
lemma map_apply (θ : Fin (m + 1) →o Fin (n + 1)) (x : MultiIndex L m) (i : ι) :
    map L θ x i = θ (x i) := rfl

/-- **Changing one coordinate at a time.** A relation on comparable multi-indices which is
transitive and holds for multi-indices which differ in at most one coordinate holds for all
comparable multi-indices, provided that the number of directions is finite. -/
lemma le_induction [Finite ι] {R : ∀ x y : MultiIndex L n, x ≤ y → Prop}
    (trans : ∀ (x y z) (h : x ≤ y) (h' : y ≤ z), R x y h → R y z h' → R x z (h.trans h'))
    (refl : ∀ x, R x x le_rfl)
    (step : ∀ (i : ι) (x y) (h : x ≤ y), (∀ j ≠ i, x j = y j) → R x y h)
    {x y : MultiIndex L n} (h : x ≤ y) : R x y h := by
  classical
  have := Fintype.ofFinite ι
  -- Change the coordinates in a finite set `s`, by induction on `s`.
  suffices H : ∀ (s : Finset ι) (x y : MultiIndex L n) (h : x ≤ y), (∀ j ∉ s, x j = y j) →
      R x y h from H Finset.univ x y h (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y h hs
    obtain rfl : x = y := funext fun j ↦ hs j (by simp)
    exact refl x
  | insert i s _ ih =>
    intro x y h hs
    let z : MultiIndex L n := fun j ↦ if j = i then y j else x j
    have hz : z i = y i := by simp [z]
    have hz' (j) (hj : j ≠ i) : z j = x j := by simp [z, hj]
    have hxz : x ≤ z := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [hz]
        exact h j
      · rw [hz' j hj]
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    have hzy : z ≤ y := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [hz]
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · rw [hz' j hj]
        exact h j
    refine trans x z y hxz hzy (step i x z hxz fun j hj ↦ (hz' j hj).symm)
      (ih z y hzy fun j hj ↦ ?_)
    by_cases hji : j = i
    · rw [hji, hz]
    · rw [hz' j hji]
      exact hs j (by simp [hji, hj])

section Option

variable {κ : Type*} {L : Set κ}

/-- Add one coordinate in the new direction, which is not reversed. -/
@[expose]
def cons (L : Set κ) (n : ℕ) :
    Fin (n + 1) × MultiIndex L n ⥤ MultiIndex (some '' L) n where
  obj x i := i.elim x.1 x.2
  map {x y} f := homOfLE fun i ↦ by
    cases i with
    | none => exact ⟨fun _ ↦ leOfHom f.1, fun h ↦ by simp at h⟩
    | some k => exact ⟨fun h ↦ (leOfHom f.2 k).1 (by simpa using h),
        fun h ↦ (leOfHom f.2 k).2 (by simpa using h)⟩

/-- Split off the coordinate in the new direction. -/
@[expose]
def split (L : Set κ) (n : ℕ) :
    MultiIndex (some '' L) n ⥤ Fin (n + 1) × MultiIndex L n where
  obj x := (x none, fun k ↦ x (some k))
  map {x y} f := (homOfLE ((leOfHom f none).1 (by simp)),
    homOfLE fun k ↦ by simpa using leOfHom f (some k))

@[simp]
lemma cons_obj_none (x : Fin (n + 1) × MultiIndex L n) : (cons L n).obj x none = x.1 := rfl

@[simp]
lemma cons_obj_some (x : Fin (n + 1) × MultiIndex L n) (k : κ) :
    (cons L n).obj x (some k) = x.2 k := rfl

@[simp]
lemma split_obj (x : MultiIndex (some '' L) n) :
    (split L n).obj x = (x none, fun k ↦ x (some k)) := rfl

@[simp]
lemma cons_comp_split : cons L n ⋙ split L n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

@[simp]
lemma split_comp_cons : split L n ⋙ cons L n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ funext fun i ↦ by cases i <;> rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- Two multi-indices agree outside of the new direction exactly when their splittings have the
same second component. -/
lemma forall_ne_none_iff {x y : MultiIndex (some '' L) n} :
    (∀ i ≠ none, x i = y i) ↔ ((split L n).obj x).2 = ((split L n).obj y).2 :=
  ⟨fun h ↦ funext fun k ↦ h (some k) (by simp), fun h i hi ↦ by
    cases i with
    | none => exact absurd rfl hi
    | some k => exact congrFun h k⟩

/-- Two multi-indices agree outside of the direction `k` exactly when their splittings have the same
first component and second components agreeing outside of `k`. -/
lemma forall_ne_some_iff {x y : MultiIndex (some '' L) n} {k : κ} :
    (∀ i ≠ some k, x i = y i) ↔ ((split L n).obj x).1 = ((split L n).obj y).1 ∧
      ∀ j ≠ k, ((split L n).obj x).2 j = ((split L n).obj y).2 j :=
  ⟨fun h ↦ ⟨h none (by simp), fun j hj ↦ h (some j) (by simpa using hj)⟩, fun h i hi ↦ by
    cases i with
    | none => exact h.1
    | some j => exact h.2 j (by simpa using hi)⟩

/-- Repeat the coordinate in the first direction. -/
@[expose]
def duplicate (L : Set κ) (n : ℕ) :
    MultiIndex (some '' L) n ⥤ MultiIndex (some '' (some '' L)) n where
  obj x i := i.elim (x none) x
  map {x y} f := homOfLE fun i ↦ by
    cases i with
    | none => exact ⟨fun _ ↦ (leOfHom f none).1 (by simp), fun h ↦ by simp at h⟩
    | some k => exact ⟨fun h ↦ (leOfHom f k).1 (by simpa using h),
        fun h ↦ (leOfHom f k).2 (by simpa using h)⟩

/-- Repeating the first coordinate is compatible with monotone maps acting on all coordinates. -/
lemma duplicate_comp_map (L : Set κ) (θ : Fin (m + 1) →o Fin (n + 1)) :
    duplicate L m ⋙ (map (some '' (some '' L)) θ).monotone.functor =
      (map (some '' L) θ).monotone.functor ⋙ duplicate L n :=
  CategoryTheory.Functor.ext (fun _ ↦ funext fun i ↦ by cases i <;> rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _

end Option

end MultiIndex

end TauCeti
