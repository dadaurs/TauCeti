/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.CotangentComplex.ZMod
public import TauCeti.RingTheory.CotangentComplex.TransitivityPolynomial

/-!
# Examples of the cotangent transitivity maps

For `ℚ → ℚ[X] → ℚ[X]` the first transitivity map has nonzero value on `dX` in degree zero.
For `ℤ → ℤ → ℤ/3` the second map has nonzero value on the conormal generator in degree `-1`.
-/

public section

open CategoryTheory Algebra.CotangentComplex TauCeti
open scoped Polynomial

universe w w' u

example [HasDerivedCategory.{w} (ModuleCat.{0} ℚ[X])] :
    ((DerivedCategory.homologyFunctor _ 0).map (firstMap ℚ ℚ[X] ℚ[X]) ≫
      (homologyZeroIso ℚ ℚ[X]).hom).hom
        (((homologyZeroIso ℚ ℚ[X]).inv ≫
          (DerivedCategory.homologyFunctor _ 0).map
            ((derivedExtendScalarsId ℚ[X]).inv.app (Algebra.CotangentComplex ℚ ℚ[X]))).hom
            (KaehlerDifferential.D ℚ ℚ[X] Polynomial.X)) ≠ 0 := by
  rw [firstMap_self_right, ← ModuleCat.comp_apply, Category.assoc, ← Category.assoc
    ((DerivedCategory.homologyFunctor _ 0).map _), ← Functor.map_comp,
    Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  change KaehlerDifferential.D ℚ ℚ[X] Polynomial.X ≠ 0
  intro h
  have e := congrArg (KaehlerDifferential.polynomialEquiv ℚ) h
  simp [KaehlerDifferential.polynomialEquiv_D] at e

example [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 3))] :
    ((homologyNegOneZModIso 3).inv ≫
      (DerivedCategory.homologyFunctor _ (-1)).map (secondMap ℤ ℤ (ZMod 3)) ≫
        (homologyNegOneZModIso 3).hom).hom (1 : ZMod 3) ≠ 0 := by
  rw [secondMap_self_left, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  exact one_ne_zero

open Pretriangulated in
example (A σ τ : Type u) [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial σ A))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (MvPolynomial τ (MvPolynomial σ A)))] :
    Triangle.mk (firstMap A (MvPolynomial σ A) (MvPolynomial τ (MvPolynomial σ A)))
      (secondMap A (MvPolynomial σ A) (MvPolynomial τ (MvPolynomial σ A))) 0 ∈ distTriang _ :=
  distinguished_of_retracts (.id A _) (.id A _) rfl (.id _ _) (.id _ _) rfl
