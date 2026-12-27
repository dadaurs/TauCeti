/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Cofree

/-!
# The internal Hom out of a monoid is a comonad

Let `A` be a monoid object such that tensoring on the left with `A` has a right adjoint `ihom A`.
Evaluation at the unit gives a counit `ihom A ⟶ 𝟭 C`, and precomposition with the multiplication
gives a comultiplication `ihom A ⟶ ihom A ⋙ ihom A`. On elements, the comultiplication sends `f` to
`a ↦ (x ↦ f (x * a))`. This file constructs these two transformations and proves the two counit
laws. It also shows that precomposition with a morphism `s : A ⟶ A` is compatible with the
comultiplication on both sides when `s` commutes with the multiplications on the left and on the
right, for instance when `s` is the multiplication by a central element.

## Main definitions

* `TauCeti.ihomCounit A : ihom A ⟶ 𝟭 C`: evaluation at the unit.
* `TauCeti.ihomComul A : ihom A ⟶ ihom A ⋙ ihom A`: precomposition with the multiplication.

## Main results

* `TauCeti.ihomComul_app_comp_ihomCounit_app` and `TauCeti.ihomComul_app_comp_map_ihomCounit_app`:
  the counit laws.
* `TauCeti.ihomComul_app_comp_pre_app` and `TauCeti.ihomComul_app_comp_map_pre_app`: compatibility
  with precomposition by a morphism that commutes with the multiplications.
-/

public section

open CategoryTheory MonoidalCategory MonObj MonoidalClosed

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A] [Closed A]

private lemma uncurry_cofreeModAction_eq (X : C) : uncurry (cofreeModAction A X) =
    (α_ A A _).inv ≫ μ[A] ▷ _ ≫ (ihom.ev A).app X := by
  have h := uncurry_cofreeModAction A (𝟙 ((ihom A).obj X))
  rwa [whiskerLeft_id, Category.id_comp, uncurry_id_eq_ev, freeMod_smul, Category.assoc] at h

/-- Evaluation at the unit of the monoid `A`, as a transformation from the internal Hom out of `A`
to the identity. -/
noncomputable def ihomCounit : ihom A ⟶ 𝟭 C where
  app := cofreeModπ A
  naturality _ _ f := cofreeModπ_naturality A f

@[simp]
lemma ihomCounit_app (X : C) : (ihomCounit A).app X = cofreeModπ A X := (rfl)

/-- Precomposition with the multiplication of the monoid `A`, as a transformation from the internal
Hom out of `A` to its square. -/
noncomputable def ihomComul : ihom A ⟶ ihom A ⋙ ihom A where
  app X := curry (cofreeModAction A X)
  naturality X Y f := by
    have h : A ◁ (ihom A).map f ≫ cofreeModAction A Y = cofreeModAction A X ≫ (ihom A).map f := by
      apply uncurry_injective
      rw [uncurry_cofreeModAction, uncurry_natural_right]
      rw [uncurry_ihom_map, uncurry_cofreeModAction_eq, freeMod_smul, Category.assoc, Category.assoc,
        Category.assoc]
    rw [← curry_natural_left, h, curry_natural_right, Functor.comp_map]

@[simp]
lemma ihomComul_app (X : C) : (ihomComul A).app X = curry (cofreeModAction A X) := (rfl)

/-- The first counit law: the comultiplication followed by evaluation of the outer variable at the
unit is the identity. -/
theorem ihomComul_app_comp_ihomCounit_app (X : C) :
    (ihomComul A).app X ≫ (ihomCounit A).app ((ihom A).obj X) = 𝟙 _ := by
  have h := cofreeModLift_π A ((cofreeMod A).obj X) (𝟙 ((ihom A).obj X))
  rwa [cofreeModLift_hom, Category.comp_id, cofreeMod_smul] at h

/-- The second counit law: the comultiplication followed by evaluation of the inner variable at the
unit is the identity. -/
theorem ihomComul_app_comp_map_ihomCounit_app (X : C) :
    (ihomComul A).app X ≫ (ihom A).map ((ihomCounit A).app X) = 𝟙 _ := by
  rw [ihomComul_app, ihomCounit_app, ← curry_natural_right]
  exact (congrArg curry (cofreeModAction_π A X)).trans (by rw [← uncurry_id_eq_ev, curry_uncurry])

variable {A} {s : A ⟶ A}

/-- After uncurrying twice, the comultiplication is precomposition with the multiplication. -/
private lemma uncurry_uncurry_comp_ihomComul_app {X Y : C} (f : Y ⟶ A ⟶[C] X) :
    uncurry (uncurry (f ≫ (ihomComul A).app X)) = (α_ A A Y).inv ≫ μ[A] ▷ Y ≫ uncurry f := by
  rw [ihomComul_app, uncurry_natural_left, uncurry_curry, uncurry_cofreeModAction, freeMod_smul,
    Category.assoc]

/-- The comultiplication is compatible with precomposition by `s` in the outer variable, if `s`
commutes with the multiplications on the left. -/
theorem ihomComul_app_comp_pre_app (hs : A ◁ s ≫ μ[A] = μ[A] ≫ s) (X : C) :
    (ihomComul A).app X ≫ (pre s).app ((ihom A).obj X) = (pre s).app X ≫ (ihomComul A).app X := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomComul_app, uncurry_pre, uncurry_pre_app, uncurry_natural_left,
    ihomComul_app, uncurry_curry, uncurry_cofreeModAction_eq, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc]

/-- The comultiplication is compatible with precomposition by `s` in the inner variable, if `s`
commutes with the multiplications on the right. -/
theorem ihomComul_app_comp_map_pre_app (hs : s ▷ A ≫ μ[A] = μ[A] ≫ s) (X : C) :
    (ihomComul A).app X ≫ (ihom A).map ((pre s).app X) = (pre s).app X ≫ (ihomComul A).app X := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomComul_app, uncurry_pre, uncurry_natural_right, ihomComul_app,
    uncurry_curry, uncurry_pre_app, uncurry_cofreeModAction_eq, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc]

end TauCeti
