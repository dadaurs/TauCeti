/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Preadditive inserters

For additive functors, the maps satisfying the intertwining relation form
an additive subgroup of the underlying morphisms. This gives the additive
structure on morphisms of modules with a localized Frobenius.
-/

public section

namespace CategoryTheory.Inserter

open Preadditive

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Underlying maps satisfying the intertwining relation. -/
@[expose] def intertwiningSubgroup (X Y : Inserter F G) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | F.map f ≫ Y.hom = X.hom ≫ G.map f}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    rw [Functor.map_add, Functor.map_add, add_comp, comp_add, hf, hg]
  zero_mem' := by simp
  neg_mem' := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at *
    rw [Functor.map_neg, Functor.map_neg, neg_comp, comp_neg, hf]

/-- Identify morphisms with the subgroup of intertwining maps. -/
@[expose] def intertwiningEquiv (X Y : Inserter F G) :
    (X ⟶ Y) ≃ intertwiningSubgroup X Y where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance preadditiveOfAdditive : Preadditive (Inserter F G) where
  homGroup X Y := (intertwiningEquiv X Y).addCommGroup
  add_comp _ _ _ _ _ _ := hom_ext <| add_comp ..
  comp_add _ _ _ _ _ _ := hom_ext <| comp_add ..

instance : (proj F G).Additive where
  map_add := by intros; rfl

@[simp] theorem add_hom {X Y : Inserter F G} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := (rfl)

@[simp] theorem zero_hom (X Y : Inserter F G) :
    (0 : X ⟶ Y).hom = 0 := (rfl)

end CategoryTheory.Inserter
