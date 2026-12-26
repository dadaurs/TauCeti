/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic

import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Functoriality of the restriction of morphisms between pullbacks

For a morphism `φ : f₁^* M₁ ⟶ f₂^* M₂` between pullbacks of sheaves of modules to a scheme `Y`, and
`g : Y' ⟶ Y`, the restriction `TauCeti.AlgebraicGeometry.Descent.modulesPullHom φ g` is the morphism
`(g ≫ f₁)^* M₁ ⟶ (g ≫ f₂)^* M₂` given by `g^* φ`. This file records that it is functorial in `g` and
in `φ`. These are the general properties of
`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom` in Mathlib, stated in the categories
of sheaves of modules rather than in the fibres of the pseudofunctor.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.modulesPullHom_id` and
  `TauCeti.AlgebraicGeometry.Descent.modulesPullHom_modulesPullHom`: restriction along the identity
  and along a composite.
* `TauCeti.AlgebraicGeometry.Descent.modulesPullHom_id_self` and
  `TauCeti.AlgebraicGeometry.Descent.modulesPullHom_comp`: restriction of an identity and of a
  composite.
* `TauCeti.AlgebraicGeometry.Descent.modulesPullHom_map`: restriction of the pullback of a morphism.
* `TauCeti.AlgebraicGeometry.Descent.modulesPullHom_congr`: restriction along equal morphisms.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Descent

variable {X₁ X₂ X₃ Y Y' Y'' : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
  {M₁ : X₁.Modules} {M₂ : X₂.Modules} {M₃ : X₃.Modules}

/-- Restriction along the identity does nothing. -/
@[simp]
theorem modulesPullHom_id
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂) :
    modulesPullHom φ (𝟙 Y) f₁ f₂ (Category.id_comp f₁) (Category.id_comp f₂) = φ := by
  rw [modulesPullHom_eq_pullHom]
  exact Pseudofunctor.LocallyDiscreteOpToCat.pullHom_id (F := modulesPseudofunctor) (M₁ := M₁)
    (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ

/-- Restriction along `g` and then along `g'` is restriction along `g' ≫ g`. -/
theorem modulesPullHom_modulesPullHom
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂) (g : Y' ⟶ Y)
    (g' : Y'' ⟶ Y') {a : Y' ⟶ X₁} {b : Y' ⟶ X₂} {a' : Y'' ⟶ X₁} {b' : Y'' ⟶ X₂}
    (ha : g ≫ f₁ = a) (hb : g ≫ f₂ = b) (ha' : g' ≫ a = a') (hb' : g' ≫ b = b') :
    modulesPullHom (modulesPullHom φ g a b ha hb) g' a' b' ha' hb' =
      modulesPullHom φ (g' ≫ g) a' b' (by rw [Category.assoc, ha, ha'])
        (by rw [Category.assoc, hb, hb']) := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  exact Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom (F := modulesPseudofunctor) (M₁ := M₁)
    (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ g a b g' a' b' ha hb ha' hb'

/-- The restriction of an identity morphism is the identity. -/
@[simp]
theorem modulesPullHom_id_self (g : Y' ⟶ Y) {a : Y' ⟶ X₁} (ha : g ≫ f₁ = a) :
    modulesPullHom (𝟙 ((Scheme.Modules.pullback f₁).obj M₁)) g a a ha ha = 𝟙 _ := by
  rw [modulesPullHom_eq_pullHom]
  exact Pseudofunctor.pullHom_id_self (F := modulesPseudofunctor) (M := M₁) f₁ g a ha

/-- The restriction of a composite is the composite of the restrictions. -/
theorem modulesPullHom_comp
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (ψ : (Scheme.Modules.pullback f₂).obj M₂ ⟶ (Scheme.Modules.pullback f₃).obj M₃) (g : Y' ⟶ Y)
    {a : Y' ⟶ X₁} {b : Y' ⟶ X₂} {c : Y' ⟶ X₃} (ha : g ≫ f₁ = a) (hb : g ≫ f₂ = b)
    (hc : g ≫ f₃ = c) :
    modulesPullHom (φ ≫ ψ) g a c ha hc =
      modulesPullHom φ g a b ha hb ≫ modulesPullHom ψ g b c hb hc := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  exact Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
    (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) φ ψ g a b c ha hb hc

/-- The restriction of the pullback of a morphism `a` is the pullback of `a`. -/
theorem modulesPullHom_map {N₁ : X₁.Modules} (a : M₁ ⟶ N₁) (g : Y' ⟶ Y) {a₁ : Y' ⟶ X₁}
    (ha : g ≫ f₁ = a₁) :
    modulesPullHom ((Scheme.Modules.pullback f₁).map a) g a₁ a₁ ha ha =
      (Scheme.Modules.pullback a₁).map a := by
  rw [modulesPullHom_eq_pullHom]
  exact Pseudofunctor.pullHom_map (F := modulesPseudofunctor) a f₁ g a₁ ha

/-- Restrictions along equal morphisms agree. -/
theorem modulesPullHom_congr
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    {g g' : Y' ⟶ Y} (h : g = g') {a : Y' ⟶ X₁} {b : Y' ⟶ X₂} (ha : g ≫ f₁ = a) (hb : g ≫ f₂ = b) :
    modulesPullHom φ g a b ha hb = modulesPullHom φ g' a b (h ▸ ha) (h ▸ hb) := by
  subst h
  rfl

end TauCeti.AlgebraicGeometry.Descent
