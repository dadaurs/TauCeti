/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import TauCeti.RingTheory.Flat.Amitsur.WittVector.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.LinearAlgebra.PiTensorProduct.Localization
import TauCeti.RingTheory.WittVector.Truncated.Localization

/-!
# Localization of the Amitsur complex for truncated Witt vectors

Let `T` be a submonoid of a commutative ring `A`, for instance the powers of an element `d`. The
Teichmüller representatives of the elements of `T` form a submonoid of `W_m(A)`. If `S → S'` is a
homomorphism of `A`-algebras which is the localization of `S` at `T`, then `W_m(S) → W_m(S')` is the
localization of the `W_m(A)`-module `W_m(S)` at this submonoid. This file deduces that for a
localization `B → B'` of `A`-algebras at `T` the map from the complex with terms
`W_m(B^{⊗ (n + 1)}) ⊗ M` to the complex with terms `W_m(B'^{⊗ (n + 1)}) ⊗ M` is a localization in
each degree. Here `M` is any `W_m(A)`-module. The tensor powers of `B'` over `A` are also its tensor
powers over the localization of `A` at `T`.

The statement is restricted to finite length. An element of `W(S')` has infinitely many coordinates,
which need not have a common denominator, so `W(S')` is in general not a localization of `W(S)`.

## Main results

* `CommAlgCat.isLocalizedModule_truncatedWittVector_map`: truncated Witt vectors of a localization.
* `TauCeti.Amitsur.isLocalizedModule_truncatedWittComplex_map`: localization of the terms of the
  complex.
-/

public section

open CategoryTheory TensorProduct TruncatedWittVector
open scoped Simplicial

universe u v w

variable {p : ℕ} [Fact p.Prime] (m : ℕ) {A : Type u} [CommRing A] (T : Submonoid A)

/-- Let `S → S'` be a homomorphism of commutative `A`-algebras which is the localization of `S` at a
submonoid `T` of `A`. Then `W_m(S) → W_m(S')` is the localization of the `W_m(A)`-module `W_m(S)` at
the Teichmüller representatives of the elements of `T`. -/
instance CommAlgCat.isLocalizedModule_truncatedWittVector_map {S S' : CommAlgCat.{w} A}
    (φ : S ⟶ S') [IsLocalizedModule T φ.hom.toLinearMap] :
    IsLocalizedModule (T.map (teichmuller p m))
      ((CommAlgCat.truncatedWittVector p m A).map φ).hom.toLinearMap := by
  let _ : Algebra S S' := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower A S S' := .of_algebraMap_eq fun a ↦ (φ.hom.commutes a).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid S T) S' :=
    isLocalizedModule_iff_isLocalization.mp ‹IsLocalizedModule T φ.hom.toLinearMap›
  let F := CommAlgCat.truncatedWittVector p m A
  let _ : Algebra (F.obj S) (F.obj S') := (F.map φ).hom.toRingHom.toAlgebra
  have : IsScalarTower (TruncatedWittVector p m A) (F.obj S) (F.obj S') :=
    .of_algebraMap_eq fun a ↦ ((F.map φ).hom.commutes a).symm
  have hT : Algebra.algebraMapSubmonoid (F.obj S) (T.map (teichmuller p m)) =
      (Algebra.algebraMapSubmonoid S T).map (teichmuller p m) :=
    have h : ((algebraMap (TruncatedWittVector p m A) (F.obj S) : _ →* F.obj S)).comp
        (teichmuller p m) = (teichmuller p m).comp (algebraMap A S : A →* S) :=
      MonoidHom.ext fun a ↦ map_teichmuller p m (algebraMap A S) a
    (Submonoid.map_map T _ _).trans ((congrArg T.map h).trans (Submonoid.map_map T _ _).symm)
  refine isLocalizedModule_iff_isLocalization.mpr ?_
  rw [hT]
  exact isLocalization_teichmuller m _

namespace TauCeti.Amitsur

/-- Let `B → B'` be a homomorphism of commutative `A`-algebras which is the localization of `B` at a
submonoid `T` of `A`, and let `M` be a `W_m(A)`-module. Then in each degree the induced map of
complexes `W_m(B^{⊗ (n + 1)}) ⊗ M → W_m(B'^{⊗ (n + 1)}) ⊗ M` is the localization at the Teichmüller
representatives of the elements of `T`. -/
instance isLocalizedModule_truncatedWittComplex_map {B B' : CommAlgCat.{v} A}
    (φ : B ⟶ B') [IsLocalizedModule T φ.hom.toLinearMap]
    (M : ModuleCat.{w} (TruncatedWittVector p m A)) (n : ℕ) :
    IsLocalizedModule (T.map (teichmuller p m))
      ((((truncatedWittComplex p m A).map φ).app M).f n).hom := by
  have : IsLocalizedModule T (((cosimplicialAlgebra A).map φ).app ⦋n⦌).hom.toLinearMap := by
    have := PiTensorProduct.isLocalizedModule_map T fun _ : Fin (n + 1) ↦ φ.hom.toLinearMap
    rwa [← PiTensorProduct.mapAlgHom_toLinearMap] at this
  exact IsLocalizedModule.rTensor (A := TruncatedWittVector p m A) (T.map (teichmuller p m))
    ((CommAlgCat.truncatedWittVector p m A).map
      (((cosimplicialAlgebra A).map φ).app ⦋n⦌)).hom.toLinearMap

end TauCeti.Amitsur
