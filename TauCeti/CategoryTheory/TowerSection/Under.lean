/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The category under a tower section

For a section `A`, the under category of `A` is equivalent to sections of the tower
of under categories of the objects `A.obj n`. Restricting an object of an under category
involves precomposition by the comparison isomorphism of `A`.

This is the ordinary categorical passage to relative objects in the limit description
of Scholze, *Geometry and Higher Category Theory*, Proposition 6.2.
-/

@[expose] public section

universe v u

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  (A : TowerSection R)

/-- Restrict an arrow under the next level of `A` to an arrow under the current level. -/
@[implicit_reducible]
def underTransition (n : ℕ) : Under (A.obj (n + 1)) ⥤ Under (A.obj n) :=
  Under.post (R n) ⋙ Under.map (A.step n).hom

@[simp]
lemma underTransition_obj_right (n : ℕ) (X : Under (A.obj (n + 1))) :
    ((A.underTransition n).obj X).right = (R n).obj X.right := rfl

@[simp]
lemma underTransition_obj_hom (n : ℕ) (X : Under (A.obj (n + 1))) :
    ((A.underTransition n).obj X).hom = (A.step n).hom ≫ (R n).map X.hom := rfl

@[simp]
lemma underTransition_map_right (n : ℕ) {X Y : Under (A.obj (n + 1))} (f : X ⟶ Y) :
    ((A.underTransition n).map f).right = (R n).map f.right := rfl

/-- Sections of the tower of under categories of `A`. -/
abbrev UnderSection :=
  TowerSection (C := fun n ↦ Under (A.obj n)) (underTransition A)

/-- Evaluate an arrow out of a section at each level. -/
@[simps]
def underToSection : Under A ⥤ UnderSection A where
  obj B :=
    { obj n := Under.mk (B.hom.app n)
      step n := Under.isoMk (B.right.step n) (B.hom.comm n).symm }
  map f :=
    { app n := Under.homMk (f.right.app n) (congrArg (fun g ↦ g.app n) (Under.w f))
      comm n := Under.UnderMorphism.ext (f.right.comm n) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Assemble the arrows and isomorphisms under the individual levels into one arrow of
sections. -/
@[simps]
def sectionToUnder : UnderSection A ⥤ Under A where
  obj B :=
    Under.mk (Y :=
      { obj n := (B.obj n).right
        step n := (Under.forget _).mapIso (B.step n) })
      { app n := (B.obj n).hom
        comm n := (Under.w (B.step n).hom).symm }
  map f :=
    Under.homMk
      { app n := (f.app n).right
        comm n := congrArg Under.Hom.right (f.comm n) }
      (hom_ext fun n ↦ Under.w (f.app n))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Passing to the category under a section commutes with the tower pseudolimit. -/
@[simps functor inverse]
def underEquivalence : Under A ≌ UnderSection A where
  functor := underToSection A
  inverse := sectionToUnder A
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

@[simp]
lemma underToSection_comp_evaluation (n : ℕ) :
    A.underToSection ⋙ evaluation (C := fun k ↦ Under (A.obj k)) A.underTransition n =
      Under.post (evaluation R n) := rfl

@[simp]
lemma sectionToUnder_comp_post (n : ℕ) :
    A.sectionToUnder ⋙ Under.post (evaluation R n) =
      evaluation (C := fun k ↦ Under (A.obj k)) A.underTransition n := rfl

end CategoryTheory.TowerSection
