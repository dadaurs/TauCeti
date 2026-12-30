/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.EqToHom

/-!
# Morphisms which agree up to an isomorphism of the targets

Two morphisms `φ : x ⟶ y` and `φ' : x' ⟶ y'` of a category *agree up to the target* if `x = x'` and
if there is an isomorphism `y ≅ y'` which carries `φ` to `φ'`. This relation is used for maps of
algebras with values in unit algebras, which are determined only up to isomorphism, while the
sources are given on the nose.

## Main definitions and results

* `CategoryTheory.AgreeUpToTarget φ φ'`
* `CategoryTheory.AgreeUpToTarget.map`, `CategoryTheory.AgreeUpToTarget.comp_left`: the relation is
  compatible with functors and with composition.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {x y x' y' x'' y'' w w' : C}

/-- Two morphisms agree up to the target if their sources are equal and if an isomorphism of the
targets carries one to the other. -/
@[expose]
def AgreeUpToTarget (φ : x ⟶ y) (φ' : x' ⟶ y') : Prop :=
  ∃ (h : x = x') (θ : y ≅ y'), φ ≫ θ.hom = eqToHom h ≫ φ'

namespace AgreeUpToTarget

lemma refl (φ : x ⟶ y) : AgreeUpToTarget φ φ := ⟨rfl, Iso.refl _, by simp⟩

lemma comp_iso (φ : x ⟶ y) (θ : y ≅ y') : AgreeUpToTarget φ (φ ≫ θ.hom) := ⟨rfl, θ, by simp⟩

lemma comp_isIso (φ : x ⟶ y) (θ : y ⟶ y') [IsIso θ] : AgreeUpToTarget φ (φ ≫ θ) :=
  comp_iso φ (asIso θ)

lemma symm {φ : x ⟶ y} {φ' : x' ⟶ y'} (h : AgreeUpToTarget φ φ') : AgreeUpToTarget φ' φ := by
  obtain ⟨rfl, θ, h⟩ := h
  exact ⟨rfl, θ.symm, by simp [← cancel_mono θ.hom, h]⟩

lemma trans {φ : x ⟶ y} {φ' : x' ⟶ y'} {φ'' : x'' ⟶ y''} (h : AgreeUpToTarget φ φ')
    (h' : AgreeUpToTarget φ' φ'') : AgreeUpToTarget φ φ'' := by
  obtain ⟨rfl, θ, h⟩ := h
  obtain ⟨rfl, θ', h'⟩ := h'
  exact ⟨rfl, θ ≪≫ θ', by simp [reassoc_of% h, h']⟩

lemma of_arrow_eq {φ : x ⟶ y} {φ' : x' ⟶ y'} (h : Arrow.mk φ = Arrow.mk φ') :
    AgreeUpToTarget φ φ' := by
  obtain rfl : x = x' := congrArg (fun f : Arrow C ↦ f.left) h
  obtain rfl : y = y' := congrArg (fun f : Arrow C ↦ f.right) h
  obtain rfl := Arrow.mk_injective _ _ h
  exact refl φ

lemma map {φ : x ⟶ y} {φ' : x' ⟶ y'} (h : AgreeUpToTarget φ φ') (F : C ⥤ D) :
    AgreeUpToTarget (F.map φ) (F.map φ') := by
  obtain ⟨rfl, θ, h⟩ := h
  exact ⟨rfl, F.mapIso θ, by simp [← F.map_comp, h]⟩

/-- Composition with equal morphisms into the source. -/
lemma comp_left {φ : x ⟶ y} {φ' : x' ⟶ y'} (h : AgreeUpToTarget φ φ') {α : w ⟶ x} {α' : w' ⟶ x'}
    (hα : Arrow.mk α = Arrow.mk α') : AgreeUpToTarget (α ≫ φ) (α' ≫ φ') := by
  obtain rfl : w = w' := congrArg (fun f : Arrow C ↦ f.left) hα
  obtain rfl : x = x' := congrArg (fun f : Arrow C ↦ f.right) hα
  obtain rfl := Arrow.mk_injective _ _ hα
  obtain ⟨_, θ, h⟩ := h
  exact ⟨rfl, θ, by simpa using congrArg (α ≫ ·) h⟩

end AgreeUpToTarget

/-- Functors preserve equality of morphisms. -/
lemma Functor.arrow_map_eq (F : C ⥤ D) {φ : x ⟶ y} {φ' : x' ⟶ y'}
    (h : Arrow.mk φ = Arrow.mk φ') : Arrow.mk (F.map φ) = Arrow.mk (F.map φ') :=
  congrArg F.mapArrow.obj h

lemma arrow_comp_eq {φ : x ⟶ y} {φ' : x' ⟶ y'} (h : Arrow.mk φ = Arrow.mk φ') {α : w ⟶ x}
    {α' : w' ⟶ x'} (hα : Arrow.mk α = Arrow.mk α') : Arrow.mk (α ≫ φ) = Arrow.mk (α' ≫ φ') := by
  obtain rfl : w = w' := congrArg (fun f : Arrow C ↦ f.left) hα
  obtain rfl : x = x' := congrArg (fun f : Arrow C ↦ f.right) hα
  obtain rfl : y = y' := congrArg (fun f : Arrow C ↦ f.right) h
  obtain rfl := Arrow.mk_injective _ _ hα
  obtain rfl := Arrow.mk_injective _ _ h
  rfl

lemma arrow_inv_eq {φ : x ⟶ y} {φ' : x' ⟶ y'} [IsIso φ] [IsIso φ']
    (h : Arrow.mk φ = Arrow.mk φ') : Arrow.mk (inv φ) = Arrow.mk (inv φ') := by
  obtain rfl : x = x' := congrArg (fun f : Arrow C ↦ f.left) h
  obtain rfl : y = y' := congrArg (fun f : Arrow C ↦ f.right) h
  obtain rfl := Arrow.mk_injective _ _ h
  rfl

lemma arrow_eqToHom_comp (h : x = x') (φ : x' ⟶ y) (h' : y = y') :
    Arrow.mk (eqToHom h ≫ φ ≫ eqToHom h') = Arrow.mk φ := by
  subst h h'
  simp

end CategoryTheory
