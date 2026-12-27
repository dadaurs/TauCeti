/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.MultiIndex

/-!
# The cartesian nerve of a category with several classes of morphisms

Let `C` be a category, `ι` a set of directions, `E i` a class of morphisms of `C` for every
direction `i`, and `L` a set of directions. A *cartesian multigrid* is a functor `F` from the
multi-indices `ι → [n]`, with the directions in `L` reversed, to `C`, which sends the morphisms in
the direction `i` into `E i` and the rectangles in two different directions to pullback squares.

The *cartesian multinerve* is the simplicial set whose `n`-simplices are these multigrids, a
monotone map acting by precomposition in all directions at once. For `ι = {1, …, k}` it is the
simplicial set `δ*_{k,L} N(C)^cart_{E₁,…,E_k}` of Liu and Zheng: the diagonal of the restricted
multisimplicial nerve in which the directions in `L` are taken opposite.

If `E₁` and `E₂` are contained in a class `E₀` which is stable under composition, then restriction
to the diagonal of the first two directions is a map
`δ*_{k,L} N(C)^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} N(C)^cart_{E₀,E₃,…,E_k}`. The first two
directions are not reversed.

## Main declarations

* `TauCeti.IsCartesianMultigrid E F`: the functor `F` is a cartesian multigrid.
* `TauCeti.cartesianMultinerve C E L`: the cartesian multinerve.
* `TauCeti.cartesianMultinerveDiagonal`: restriction to the diagonal of the first two directions.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, (0.1) and
  Theorem 0.1.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti

variable {C : Type u} [Category.{v} C] {ι : Type} {L : Set ι} {n m : ℕ}

/-- A functor `F` from the multi-indices to `C` is a cartesian multigrid if it sends the morphisms
in the direction `i` into `E i` and all rectangles in two different directions to pullback
squares. -/
structure IsCartesianMultigrid (E : ι → MorphismProperty C) (F : MultiIndex L n ⥤ C) : Prop where
  /-- The morphisms in the direction `i` lie in `E i`. -/
  mem : ∀ (i : ι) ⦃x y : MultiIndex L n⦄ (h : x ≤ y), (∀ j ≠ i, x j = y j) →
    E i (F.map (homOfLE h))
  /-- The rectangles in two different directions are pullback squares. -/
  isPullback : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃w x y z : MultiIndex L n⦄ (hwx : w ≤ x) (hwy : w ≤ y)
    (hxz : x ≤ z) (hyz : y ≤ z), (∀ l ≠ i, w l = x l) → (∀ l ≠ j, w l = y l) →
    (∀ l ≠ j, x l = z l) → (∀ l ≠ i, y l = z l) →
    IsPullback (F.map (homOfLE hwx)) (F.map (homOfLE hwy)) (F.map (homOfLE hxz))
      (F.map (homOfLE hyz))

/-- Cartesian multigrids are stable under reindexing along a monotone map. -/
lemma IsCartesianMultigrid.map_comp {E : ι → MorphismProperty C} {F : MultiIndex L n ⥤ C}
    (hF : IsCartesianMultigrid E F) (θ : Fin (m + 1) →o Fin (n + 1)) :
    IsCartesianMultigrid E ((MultiIndex.map L θ).monotone.functor ⋙ F) where
  mem i _ _ h hxy := hF.mem i ((MultiIndex.map L θ).monotone h)
    fun j hj ↦ congrArg θ (hxy j hj)
  isPullback _ _ hij _ _ _ _ hwx hwy hxz hyz h₁ h₂ h₃ h₄ :=
    hF.isPullback hij ((MultiIndex.map L θ).monotone hwx) ((MultiIndex.map L θ).monotone hwy)
      ((MultiIndex.map L θ).monotone hxz) ((MultiIndex.map L θ).monotone hyz)
      (fun l hl ↦ congrArg θ (h₁ l hl)) (fun l hl ↦ congrArg θ (h₂ l hl))
      (fun l hl ↦ congrArg θ (h₃ l hl)) (fun l hl ↦ congrArg θ (h₄ l hl))

variable (C) in
/-- The cartesian multinerve of `C` with respect to the classes `E i`, with the directions in `L`
reversed: its `n`-simplices are the cartesian multigrids of size `n`. -/
@[expose]
def cartesianMultinerve (E : ι → MorphismProperty C) (L : Set ι) : SSet.{max u v} where
  obj n := {F : MultiIndex L n.unop.len ⥤ C // IsCartesianMultigrid E F}
  map θ := TypeCat.ofHom fun F ↦
    ⟨(MultiIndex.map L θ.unop.toOrderHom).monotone.functor ⋙ F.val, F.property.map_comp _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma cartesianMultinerve_map_apply_coe {E : ι → MorphismProperty C} {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (F : (cartesianMultinerve C E L).obj m) :
    ((cartesianMultinerve C E L).map θ F).val =
      (MultiIndex.map L θ.unop.toOrderHom).monotone.functor ⋙ F.val :=
  (rfl)

section Diagonal

variable {κ : Type} {L : Set κ}

/-- Repeat the coordinate in the first direction. -/
@[expose]
def MultiIndex.duplicate (L : Set κ) (n : ℕ) :
    MultiIndex (some '' L) n ⥤ MultiIndex (some '' (some '' L)) n where
  obj x i := i.elim (x none) x
  map {x y} f := homOfLE fun i ↦ by
    cases i with
    | none => exact ⟨fun _ ↦ (leOfHom f none).1 (by simp), fun h ↦ by simp at h⟩
    | some k => exact ⟨fun h ↦ (leOfHom f k).1 (by simpa using h),
        fun h ↦ (leOfHom f k).2 (by simpa using h)⟩

/-- Repeating the first coordinate is compatible with monotone maps acting on all coordinates. -/
lemma MultiIndex.duplicate_comp_map (L : Set κ) (θ : Fin (m + 1) →o Fin (n + 1)) :
    MultiIndex.duplicate L m ⋙ (MultiIndex.map (some '' (some '' L)) θ).monotone.functor =
      (MultiIndex.map (some '' L) θ).monotone.functor ⋙ MultiIndex.duplicate L n :=
  CategoryTheory.Functor.ext (fun _ ↦ funext fun i ↦ by cases i <;> rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- The multi-index with first two coordinates `x none` and `y none`, and the others as in `x`. -/
private def between (x y : MultiIndex (some '' L) n) : MultiIndex (some '' (some '' L)) n :=
  fun i ↦ i.elim (y none) x

private lemma le_between {x y : MultiIndex (some '' L) n} (h : x ≤ y) :
    (MultiIndex.duplicate L n).obj x ≤ between x y := fun i ↦ by
  cases i with
  | none => exact ⟨fun _ ↦ (h none).1 (by simp), fun h ↦ by simp at h⟩
  | some k => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private lemma between_le {x y : MultiIndex (some '' L) n} (h : x ≤ y) :
    between x y ≤ (MultiIndex.duplicate L n).obj y := fun i ↦ by
  cases i with
  | none => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | some k => exact ⟨fun h' ↦ (h k).1 (by simpa using h'), fun h' ↦ (h k).2 (by simpa using h')⟩

private lemma between_le_between {w x y z : MultiIndex (some '' L) n} (hwy : w ≤ y) (hxz : x ≤ z) :
    between w x ≤ between y z := fun i ↦ by
  cases i with
  | none => exact ⟨fun _ ↦ (hxz none).1 (by simp), fun h ↦ by simp at h⟩
  | some k => exact ⟨fun h' ↦ (hwy k).1 (by simpa using h'),
      fun h' ↦ (hwy k).2 (by simpa using h')⟩

private lemma duplicate_congr {x y : MultiIndex (some '' L) n} {k : κ}
    (h : ∀ l ≠ some k, x l = y l) : ∀ l ≠ some (some k),
      (MultiIndex.duplicate L n).obj x l = (MultiIndex.duplicate L n).obj y l := by
  rintro (_ | l) hl
  exacts [h none nofun, h l fun h' ↦ hl (congrArg some h')]

private lemma between_congr {w x y z : MultiIndex (some '' L) n} {k : κ}
    (h : ∀ l ≠ some k, w l = y l) (h' : ∀ l ≠ some k, x l = z l) : ∀ l ≠ some (some k),
      between w x l = between y z l := by
  rintro (_ | l) hl
  exacts [h' none nofun, h l fun h' ↦ hl (congrArg some h')]

/-- Restricting a cartesian multigrid to the diagonal of the first two directions gives a cartesian
multigrid, for every class that contains the first two and is stable under composition. -/
lemma IsCartesianMultigrid.duplicate_comp {E₀ E₁ E₂ : MorphismProperty C}
    {E : κ → MorphismProperty C} [E₀.IsStableUnderComposition] (h₁ : E₁ ≤ E₀) (h₂ : E₂ ≤ E₀)
    {F : MultiIndex (some '' (some '' L)) n ⥤ C}
    (hF : IsCartesianMultigrid (fun i ↦ i.elim E₁ fun j ↦ j.elim E₂ E) F) :
    IsCartesianMultigrid (fun i ↦ i.elim E₀ E) (MultiIndex.duplicate L n ⋙ F) := by
  have comp {x y : MultiIndex (some '' L) n} (h : x ≤ y) :
      (MultiIndex.duplicate L n ⋙ F).map (homOfLE h) =
        F.map (homOfLE (le_between h)) ≫ F.map (homOfLE (between_le h)) := by
    rw [← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  have pb {w x y z : MultiIndex (some '' L) n} {k : κ} (hwx : w ≤ x) (hwy : w ≤ y)
      (hxz : x ≤ z) (hyz : y ≤ z) (h₁ : ∀ l ≠ none, w l = x l) (h₂ : ∀ l ≠ some k, w l = y l)
      (h₃ : ∀ l ≠ some k, x l = z l) (h₄ : ∀ l ≠ none, y l = z l) :
      IsPullback ((MultiIndex.duplicate L n ⋙ F).map (homOfLE hwx))
        ((MultiIndex.duplicate L n ⋙ F).map (homOfLE hwy))
        ((MultiIndex.duplicate L n ⋙ F).map (homOfLE hxz))
        ((MultiIndex.duplicate L n ⋙ F).map (homOfLE hyz)) := by
    rw [comp hwx, comp hyz]
    refine IsPullback.paste_horiz (v₁₂ := F.map (homOfLE (between_le_between hwy hxz)))
      (hF.isPullback (i := none) (j := some (some k)) nofun (le_between hwx)
        ((MultiIndex.duplicate L n).map (homOfLE hwy)).le (between_le_between hwy hxz)
        (le_between hyz) ?_ (duplicate_congr h₂) (between_congr h₂ h₃) ?_)
      (hF.isPullback (i := some none) (j := some (some k)) (by simp) (between_le hwx)
        (between_le_between hwy hxz) ((MultiIndex.duplicate L n).map (homOfLE hxz)).le
        (between_le hyz) ?_ (between_congr h₂ h₃) (duplicate_congr h₃) ?_)
    · rintro (_ | l) hl
      exacts [absurd rfl hl, rfl]
    · rintro (_ | l) hl
      exacts [absurd rfl hl, rfl]
    · rintro (_ | _ | l) hl
      exacts [rfl, absurd rfl hl, h₁ _ nofun]
    · rintro (_ | _ | l) hl
      exacts [rfl, absurd rfl hl, h₄ _ nofun]
  refine ⟨fun i x y h hxy ↦ ?_, fun i j hij w x y z hwx hwy hxz hyz h₁ h₂ h₃ h₄ ↦ ?_⟩
  · cases i with
    | none =>
      rw [comp h]
      refine E₀.comp_mem _ _ (h₁ _ (hF.mem none (le_between h) ?_))
        (h₂ _ (hF.mem (some none) (between_le h) ?_))
      · rintro (_ | l) hl
        exacts [absurd rfl hl, rfl]
      · rintro (_ | _ | l) hl
        exacts [rfl, absurd rfl hl, hxy _ (by simp)]
    | some k =>
      exact hF.mem (some (some k)) ((MultiIndex.duplicate L n).map (homOfLE h)).le
        (duplicate_congr hxy)
  · obtain _ | i := i
    · obtain _ | j := j
      · exact absurd rfl hij
      · exact pb hwx hwy hxz hyz h₁ h₂ h₃ h₄
    · obtain _ | j := j
      · exact (pb hwy hwx hyz hxz h₂ h₁ h₄ h₃).flip
      · exact hF.isPullback (i := some (some i)) (j := some (some j)) (by simpa using hij)
          ((MultiIndex.duplicate L n).map (homOfLE hwx)).le
          ((MultiIndex.duplicate L n).map (homOfLE hwy)).le
          ((MultiIndex.duplicate L n).map (homOfLE hxz)).le
          ((MultiIndex.duplicate L n).map (homOfLE hyz)).le
          (duplicate_congr h₁) (duplicate_congr h₂) (duplicate_congr h₃) (duplicate_congr h₄)

/-- The map `δ*_{k,L} N(C)^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} N(C)^cart_{E₀,E₃,…,E_k}` which
restricts a cartesian multigrid to the diagonal of the first two directions. The classes
`E₃, …, E_k` are indexed by `κ`. -/
def cartesianMultinerveDiagonal {E₀ E₁ E₂ : MorphismProperty C} (E : κ → MorphismProperty C)
    (L : Set κ) [E₀.IsStableUnderComposition] (h₁ : E₁ ≤ E₀) (h₂ : E₂ ≤ E₀) :
    cartesianMultinerve C (fun i : Option (Option κ) ↦ i.elim E₁ fun j ↦ j.elim E₂ E)
        (some '' (some '' L)) ⟶
      cartesianMultinerve C (fun i : Option κ ↦ i.elim E₀ E) (some '' L) where
  app _ := TypeCat.ofHom fun F ↦
    ⟨MultiIndex.duplicate L _ ⋙ F.val, F.property.duplicate_comp h₁ h₂⟩
  naturality _ _ θ := by
    ext F
    exact Subtype.ext (congrArg (· ⋙ F.val) (MultiIndex.duplicate_comp_map L θ.unop.toOrderHom))

@[simp]
lemma cartesianMultinerveDiagonal_app_apply_coe {E₀ E₁ E₂ : MorphismProperty C}
    (E : κ → MorphismProperty C) [E₀.IsStableUnderComposition] (h₁ : E₁ ≤ E₀) (h₂ : E₂ ≤ E₀)
    {n : SimplexCategoryᵒᵖ} (F : (cartesianMultinerve C _ (some '' (some '' L))).obj n) :
    ((cartesianMultinerveDiagonal E L h₁ h₂).app n F).val = MultiIndex.duplicate L _ ⋙ F.val :=
  (rfl)

end Diagonal

end TauCeti
