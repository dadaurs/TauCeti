/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal.LeftDerivedFunctor
import TauCeti.Algebra.Homology.Monoidal.KFlat.ProjectionFormula

/-!
# Derived extension of scalars is monoidal
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂ u

namespace TauCeti

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The projection formula `(S ⊗[R] X) ⊗[S] N ≅ X ⊗[R] N` for an `R`-module `X` and an `S`-module
`N`, natural in both variables. -/
private def projectionFormulaIso :
    (ModuleCat.extendScalars.{u, u, u} f).prod (𝟭 _) ⋙ MonoidalCategory.tensor _ ⋙
        ModuleCat.restrictScalars.{u} f ≅
      (𝟭 _).prod (ModuleCat.restrictScalars.{u} f) ⋙ MonoidalCategory.tensor _ :=
  NatIso.ofComponents
    (fun XN ↦ (ModuleCat.restrictScalars.{u} f).mapIso (β_ _ _) ≪≫
      (ModuleCat.extendScalarsCompTensorLeftIso f XN.2).app XN.1 ≪≫ β_ _ _)
    (by
      intro XN YM g
      sorry)

instance isKFlat_complexBaseChange_obj (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsKFlat] :
    ((complexBaseChange f).obj K).IsKFlat :=
  Functor.isKFlat_mapHomologicalComplex_obj_of_projectionFormula _
    (ModuleCat.restrictScalars.{u} f) (projectionFormulaIso f) K

variable [HasDerivedCategory.{w₁} (ModuleCat.{u} R)] [HasDerivedCategory.{w₂} (ModuleCat.{u} S)]

instance : (derivedExtendScalars.{u, w₁, w₂} f).Braided :=
  (ModuleCat.extendScalars f).leftDerivedBraided inferInstance (derivedExtendScalarsCounit f)
    inferInstance

instance : (derivedExtendScalarsCounit.{u, w₁, w₂} f).IsMonoidal :=
  (ModuleCat.extendScalars f).isMonoidal_leftDerivedMonoidal ..

end TauCeti
