/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Invariance of adjunctions in a bicategory

An adjunction in a bicategory can be transported along invertible 2-morphisms of the two adjoints,
and along equivalences of the two objects.

## Main definitions

* `TauCeti.adjunctionOfIsoLeft`, `TauCeti.adjunctionOfIsoRight`: replace the left or the right
  adjoint by an isomorphic 1-morphism.
* `TauCeti.adjunctionOfEquivalence`: transport of an adjunction along equivalences.
* `TauCeti.adjunctionConjugateHom`: the same when only the left adjoint is given on the other side.
-/

public section

universe w v u

open CategoryTheory Bicategory

namespace TauCeti

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B}

/-- A 1-morphism isomorphic to a left adjoint is a left adjoint of the same 1-morphism. -/
def adjunctionOfIsoLeft {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (e : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ e.hom ▷ g
  counit := g ◁ e.inv ≫ adj.counit
  left_triangle := by
    calc _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (e.hom ▷ (g ≫ f') ≫ f' ◁ g ◁ e.inv) ⊗≫
          f' ◁ adj.counit ⊗≫ 𝟙 _ := by dsimp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ e.inv) ⊗≫ (e.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫
          𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ e.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ e.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; dsimp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = _ := by rw [e.inv_hom_id]; bicategory
  right_triangle := by
    calc _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ g ◁ (e.hom ≫ e.inv) ▷ g ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
          dsimp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [e.hom_inv_id]; dsimp only [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory

/-- A 1-morphism isomorphic to a right adjoint is a right adjoint of the same 1-morphism. -/
def adjunctionOfIsoRight {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (e : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ e.hom
  counit := e.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc _ = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ f ◁ (e.hom ≫ e.inv) ▷ f ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 _ := by
          dsimp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [e.hom_inv_id]; dsimp only [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  right_triangle := by
    calc _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ ((g' ≫ f) ◁ e.hom ≫ e.inv ▷ f ▷ g') ⊗≫
          adj.counit ▷ g' ⊗≫ 𝟙 _ := by dsimp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ e.inv ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ e.hom ≫ adj.counit ▷ g') ⊗≫
          𝟙 _ := by
        have := whisker_exchange (e.inv ▷ f) e.hom
        rw [this]; bicategory
      _ = 𝟙 _ ⊗≫ e.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ e.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; dsimp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [e.inv_hom_id]; bicategory

/-- Cancellation of an equivalence in front of a 1-morphism. -/
private def cancelIso {b : B} (e : a ≌ a') (f : a' ⟶ b) : e.inv ≫ e.hom ≫ f ≅ f :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso e.counit f ≪≫ λ_ f

/-- Transport of an adjunction along equivalences of the objects. -/
def adjunctionOfEquivalence (ea : a ≌ a') (eb : b ≌ b') {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'}
    {g' : b' ⟶ a'} (adj : f ⊣ g) (h : f ≫ eb.hom ≅ ea.hom ≫ f') (h' : g ≫ ea.hom ≅ eb.hom ≫ g') :
    f' ⊣ g' :=
  adjunctionOfIsoRight (adjunctionOfIsoLeft ((ea.symm.adj.comp adj).comp eb.adj)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ h ≪≫ cancelIso ea f'))
    (whiskerLeftIso _ h' ≪≫ cancelIso eb g')

/-- The 1-morphism `g'` on the targets of two equivalences, as a 1-morphism on their sources. -/
@[expose]
def conjugateHom (ea : a ≌ a') (eb : b ≌ b') (g' : b' ⟶ a') : b ⟶ a := eb.hom ≫ g' ≫ ea.inv

/-- The conjugate of a 1-morphism is compatible with the equivalences. -/
def conjugateHomIso (ea : a ≌ a') (eb : b ≌ b') (g' : b' ⟶ a') :
    conjugateHom ea eb g' ≫ ea.hom ≅ eb.hom ≫ g' :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ ea.counit ≪≫ ρ_ g')

/-- If `f` corresponds to `f'` under equivalences and `g'` is right adjoint to `f'`, then the
conjugate of `g'` is right adjoint to `f`. -/
def adjunctionConjugateHom (ea : a ≌ a') (eb : b ≌ b') {f : a ⟶ b} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    (adj : f' ⊣ g') (h : f ≫ eb.hom ≅ ea.hom ≫ f') : f ⊣ conjugateHom ea eb g' :=
  adjunctionOfIsoLeft ((ea.adj.comp adj).comp eb.symm.adj)
    (whiskerRightIso h.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso f eb.unit.symm ≪≫ ρ_ f)

end TauCeti
