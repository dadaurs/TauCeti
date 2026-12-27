/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictReduction
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Semilinear maps on reduced algebra diagrams

A map of algebra diagrams over a homomorphism of pairs induces maps on
their reductions, and a commutative square on the underlying module diagrams.
These constructions work for any indexing category.
-/

public noncomputable section

open CategoryTheory

namespace CommAlgCat

universe v

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
  {C : Type*} [Category* C] {X : C ⥤ CommAlgCat.{v} R} {Y : C ⥤ CommAlgCat.{v} S}
  (a : X ⟶ Y ⋙ restrictScalars φ) {I : Ideal R} {J : Ideal S} (h : I.map φ ≤ J)

/-- Reduce a diagram morphism over a homomorphism of pairs. -/
@[expose] def reductionAlong (a : X ⟶ Y ⋙ restrictScalars φ) (h : I.map φ ≤ J) :
    X ⋙ reduction I ⟶ (Y ⋙ reduction J) ⋙ restrictScalars φ :=
  Functor.whiskerRight a (reduction I) ≫ Functor.whiskerLeft Y (restrictReduction φ h)

theorem reductionAlong_mk (i : C) (x : X.obj i) :
    ((reductionAlong φ a h).app i).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((a.app i).hom x) := by
  change (restrictReductionApp φ h (Y.obj i)).hom
    (((reduction I).map (a.app i)).hom (Ideal.Quotient.mk _ x)) = _
  rw [reduction_map_hom_mk]
  exact restrictReductionApp_mk _ _ _ _

theorem toReduction_reductionAlong :
    Functor.whiskerLeft X (toReduction I) ≫ reductionAlong φ a h =
      a ≫ Functor.whiskerRight (Functor.whiskerLeft Y (toReduction J)) (restrictScalars φ) := by
  apply NatTrans.ext
  funext i
  change (toReduction I).app (X.obj i) ≫ (reduction I).map (a.app i) ≫
    (restrictReduction φ h).app (Y.obj i) = a.app i ≫
      (restrictScalars φ).map ((toReduction J).app (Y.obj i))
  erw [← Category.assoc, ← (toReduction I).naturality (a.app i), Category.assoc,
    toReduction_restrictReduction]
  rfl

/-- The underlying module of a commutative algebra. -/
abbrev underlyingModule (R : Type*) [CommRing R] : CommAlgCat.{v} R ⥤ ModuleCat.{v} R :=
  forget₂ (CommAlgCat.{v} R) (AlgCat.{v} R) ⋙ forget₂ (AlgCat.{v} R) (ModuleCat.{v} R)

/-- View a diagram morphism over the coefficient map as a semilinear module map. -/
@[expose] def moduleMapAlong (a : X ⟶ Y ⋙ restrictScalars φ) :
    X ⋙ underlyingModule R ⟶ (Y ⋙ underlyingModule S) ⋙ ModuleCat.restrictScalars φ where
  app i := ModuleCat.ofHom (X := (underlyingModule R).obj (X.obj i))
    (Y := (ModuleCat.restrictScalars φ).obj ((underlyingModule S).obj (Y.obj i)))
    (a.app i).hom.toLinearMap
  naturality i j u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (a.naturality u) x

theorem moduleMapAlong_apply (i : C) (x : X.obj i) :
    ((moduleMapAlong φ a).app i).hom x = (a.app i).hom x := rfl

/-- Forgetting the algebra structure preserves the square of reduction maps. -/
theorem moduleMapAlong_reduction :
    Functor.whiskerRight (Functor.whiskerLeft X (toReduction I)) (underlyingModule R) ≫
      moduleMapAlong φ (reductionAlong φ a h) =
    moduleMapAlong φ a ≫ Functor.whiskerRight
      (Functor.whiskerRight (Functor.whiskerLeft Y (toReduction J)) (underlyingModule S))
      (ModuleCat.restrictScalars φ) := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (toReduction_reductionAlong φ a h) i) x

end CommAlgCat
