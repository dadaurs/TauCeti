/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Basic

/-!
# Simplicial sets with at most one marked map, and with all maps marked

For the category `SSet.ShapeMarked T` of simplicial sets with marked maps out of the shapes `T i`,
we describe the objects without marked maps and those with a single marked map `c : T i ⟶ X`. A
morphism from the first is a map of simplicial sets, and a morphism from the second is a map of
simplicial sets with a label of the image of `c`. Dually, a morphism to the simplicial set `X` with
all maps marked is a map of simplicial sets.

## Main definitions

* `SSet.ShapeMarked.unmarked X`: the simplicial set `X` without marked maps.
* `SSet.ShapeMarked.single c`: the simplicial set `X` with the marked map `c : T i ⟶ X`.
* `SSet.ShapeMarked.cofree X`: the simplicial set `X` with all maps `T i ⟶ X` marked.
-/

public section

open CategoryTheory Limits Simplicial

universe w u w'

namespace SSet.ShapeMarked

variable {ι : Type w'} {T : ι → SSet.{u}}

/-- A simplicial set without marked maps. -/
@[expose, simps! right]
def unmarked (T : ι → SSet.{u}) (X : SSet.{u}) : ShapeMarked T :=
  mk X (fun _ ↦ PEmpty) fun _ ↦ PEmpty.elim

instance (X : SSet.{u}) (i : ι) : IsEmpty ((unmarked T X).Label i) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- A map out of a simplicial set without marked maps is a map of simplicial sets. -/
@[expose]
def unmarkedDesc {X : SSet.{u}} {A : ShapeMarked T} (f : X ⟶ A.right) : unmarked T X ⟶ A :=
  homMk f (fun _ ↦ isEmptyElim) fun _ ↦ isEmptyElim

@[simp]
lemma unmarkedDesc_right {X : SSet.{u}} {A : ShapeMarked T} (f : X ⟶ A.right) :
    (unmarkedDesc f).right = f := (rfl)

lemma unmarked_hom_ext {X : SSet.{u}} {A : ShapeMarked T} {f g : unmarked T X ⟶ A}
    (h : f.right = g.right) : f = g :=
  hom_ext h fun _ ↦ isEmptyElim

variable {i : ι} {X : SSet.{u}}

/-- A simplicial set with a single marked map. -/
@[expose, simps! right]
def single (c : T i ⟶ X) : ShapeMarked T :=
  mk X (fun i' ↦ ULift (PLift (i' = i))) fun _ h ↦ eqToHom (congrArg T h.down.down) ≫ c

instance (c : T i ⟶ X) (i' : ι) : Subsingleton ((single c).Label i') :=
  inferInstanceAs (Subsingleton (ULift (PLift (i' = i))))

instance (c : T i ⟶ X) (i' : ι) : Small.{w} ((single c).Label i') :=
  inferInstance

/-- The label of the marked map. -/
@[expose]
def singleLabel (c : T i ⟶ X) : (single c).Label i := ⟨⟨rfl⟩⟩

@[simp]
lemma marked_singleLabel (c : T i ⟶ X) : (single c).marked (singleLabel c) = c :=
  Category.id_comp c

/-- A map out of a simplicial set with a single marked map is given by a map of simplicial sets and
a label of the image of the marked map. -/
@[expose]
def singleDesc {c : T i ⟶ X} {A : ShapeMarked T} (f : X ⟶ A.right) (m : A.Label i)
    (h : c ≫ f = A.marked m) : single c ⟶ A :=
  homMk f (fun i' h ↦ (show i' = i from h.down.down) ▸ m) fun i' ⟨⟨h'⟩⟩ ↦ by
    subst h'
    exact (congrArg (· ≫ f) (Category.id_comp c)).trans h

@[simp]
lemma singleDesc_right {c : T i ⟶ X} {A : ShapeMarked T} (f : X ⟶ A.right) (m : A.Label i)
    (h : c ≫ f = A.marked m) : (singleDesc f m h).right = f := (rfl)

@[simp]
lemma singleDesc_label {c : T i ⟶ X} {A : ShapeMarked T} (f : X ⟶ A.right) (m : A.Label i)
    (h : c ≫ f = A.marked m) : (singleDesc f m h).left.app ⟨i⟩ (singleLabel c) = m := (rfl)

lemma single_hom_ext {c : T i ⟶ X} {A : ShapeMarked T} {f g : single c ⟶ A}
    (h : f.right = g.right)
    (h' : f.left.app ⟨i⟩ (singleLabel c) = g.left.app ⟨i⟩ (singleLabel c)) : f = g :=
  hom_ext h fun i' ⟨⟨hi⟩⟩ ↦ by
    subst hi
    exact h'

lemma marked_single_comp {c : T i ⟶ X} {A : ShapeMarked T} (f : single c ⟶ A) :
    c ≫ f.right = A.marked (f.left.app ⟨i⟩ (singleLabel c)) :=
  (congrArg (· ≫ f.right) (marked_singleLabel c).symm).trans (marked_comp f (singleLabel c))

/-! ### All maps marked -/

/-- The simplicial set `X` with all maps from the shapes marked. -/
@[expose, simps! right]
def cofree (T : ι → SSet.{u}) (X : SSet.{u}) : ShapeMarked T :=
  mk X (fun i ↦ T i ⟶ X) fun _ φ ↦ φ

/-- A map to a simplicial set with all maps marked is a map of simplicial sets. -/
@[expose]
def cofreeLift {A : ShapeMarked T} {X : SSet.{u}} (f : A.right ⟶ X) : A ⟶ cofree T X :=
  homMk f (fun _ m ↦ A.marked m ≫ f) fun _ _ ↦ rfl

@[simp]
lemma cofreeLift_right {A : ShapeMarked T} {X : SSet.{u}} (f : A.right ⟶ X) :
    (cofreeLift f).right = f := (rfl)

lemma cofree_hom_ext {A : ShapeMarked T} {X : SSet.{u}} {f g : A ⟶ cofree T X}
    (h : f.right = g.right) : f = g :=
  hom_ext h fun _ m ↦ (marked_comp f m).symm.trans
    ((congrArg (A.marked m ≫ ·) h).trans (marked_comp g m))

/-- A morphism lifts against a map of simplicial sets with all maps marked if the underlying map of
simplicial sets does. -/
lemma hasLiftingProperty_cofreeLift {A B : ShapeMarked T} (f : A ⟶ B) {X Y : SSet.{u}} (p : X ⟶ Y)
    [HasLiftingProperty f.right p] :
    HasLiftingProperty f (cofreeLift p : cofree T X ⟶ cofree T Y) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  let t' : A.right ⟶ X := t.right
  let b' : B.right ⟶ Y := b.right
  have sq' : CommSq t' f.right p b' := ⟨congrArg (·.right) sq.w⟩
  exact ⟨⟨cofreeLift sq'.lift, cofree_hom_ext sq'.fac_left, cofree_hom_ext sq'.fac_right⟩⟩

/-- A map between simplicial sets without marked maps lifts against a morphism if it lifts against
the underlying map of simplicial sets. -/
lemma hasLiftingProperty_unmarkedDesc_iff {U V : SSet.{u}} (f : U ⟶ V) {A B : ShapeMarked T}
    (p : A ⟶ B) : HasLiftingProperty (unmarkedDesc f : unmarked T U ⟶ unmarked T V) p ↔
      HasLiftingProperty f p.right := by
  refine ⟨fun _ ↦ ⟨fun {t b} sq ↦ ?_⟩, fun _ ↦ ⟨fun {t b} sq ↦ ?_⟩⟩
  · have sq' : CommSq (unmarkedDesc t) (unmarkedDesc f : unmarked T U ⟶ unmarked T V) p
        (unmarkedDesc b) := ⟨unmarked_hom_ext sq.w⟩
    exact ⟨⟨sq'.lift.right, congrArg (·.right) sq'.fac_left, congrArg (·.right) sq'.fac_right⟩⟩
  · let t' : U ⟶ A.right := t.right
    let b' : V ⟶ B.right := b.right
    have sq' : CommSq t' f p.right b' := ⟨congrArg (·.right) sq.w⟩
    exact ⟨⟨unmarkedDesc sq'.lift, unmarked_hom_ext sq'.fac_left, unmarked_hom_ext sq'.fac_right⟩⟩

end SSet.ShapeMarked
