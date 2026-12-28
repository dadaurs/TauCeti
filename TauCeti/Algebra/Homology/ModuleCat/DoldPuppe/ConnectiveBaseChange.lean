/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DoldPuppe.BaseChange
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Connective
import TauCeti.Algebra.Homology.Functor.Extend
import TauCeti.Algebra.Homology.ModuleCat.Extend

/-!
# Base change on the connective derived category

Extending a projective chain representative along a ring map gives a projective
representative of the derived scalar extension. This lets us transport the Dold–Puppe
comparison to the connective derived category.
-/

public noncomputable section

universe u w w'

open CategoryTheory ComplexShape DerivedCategory TauCeti

namespace DerivedCategory.Connective

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- Compare derived scalar extension of a connective chain model with termwise extension. -/
def extendScalarsChainsHom :
    ofChains (ModuleCat.{u} R) ⋙ derivedExtendScalars.{u, w, w'} f ⟶
      (ModuleCat.extendScalars f).mapHomologicalComplex _ ⋙ ofChains (ModuleCat.{u} S) :=
  Functor.whiskerLeft (embeddingDownNat.extendFunctor _) (derivedExtendScalarsCounit f) ≫
    Functor.whiskerRight
      ((ModuleCat.extendScalars f).mapHomologicalComplexExtendIso embeddingDownNat).hom Q

/-- Degreewise flat chains compute derived extension of scalars. -/
instance isIso_extendScalarsChainsHom_app (K : ChainComplex (ModuleCat.{u} R) ℕ)
    [∀ i, Module.Flat R (K.X i)] :
    IsIso ((extendScalarsChainsHom.{u, w, w'} f).app K) := by
  have : CochainComplex.IsKFlat (K.extend embeddingDownNat) :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat _ 0 (K.flat_extend_X embeddingDownNat)
  change IsIso ((derivedExtendScalarsCounit f).app (K.extend embeddingDownNat) ≫
    Q.map (((ModuleCat.extendScalars f).mapHomologicalComplexExtendIso embeddingDownNat).hom.app K))
  infer_instance

variable {X Y : Connective (ModuleCat.{u} R)}

/-- The extended projective representative computes derived base change. -/
def Resolution.baseChangeIso (P : Resolution X) :
    (derivedExtendScalars.{u, w, w'} f).obj X.obj ≅
      (ofChains _).obj (((ModuleCat.extendScalars f).mapHomologicalComplex _).obj P.complex) :=
  (derivedExtendScalars f).mapIso P.iso.symm ≪≫
    asIso ((extendScalarsChainsHom f).app P.complex)

/-- Derived extension of scalars on connective objects. -/
def baseChange :
    Connective (ModuleCat.{u} R) ⥤ Connective (ModuleCat.{u} S) where
  obj X := ⟨(derivedExtendScalars.{u, w, w'} f).obj X.obj,
    ⟨((((ModuleCat.extendScalars f).mapHomologicalComplex (.down ℕ)).obj
      (resolution X).complex).extend embeddingDownNat),
      (resolution X).baseChangeIso f, inferInstance⟩⟩
  map g := ObjectProperty.homMk ((derivedExtendScalars f).map g.hom)
  map_id X := by ext; exact (derivedExtendScalars f).map_id X.obj
  map_comp g h := by ext; exact (derivedExtendScalars f).map_comp g.hom h.hom

/-- Every projective representative extends to a projective representative over the
target ring, even for a non-flat extension. -/
def Resolution.baseChange (P : Resolution X) :
    Resolution ((Connective.baseChange.{u, w, w'} f).obj X) where
  complex := ((ModuleCat.extendScalars f).mapHomologicalComplex _).obj P.complex
  projective i := by
    change Projective ((ModuleCat.extendScalars f).obj (P.complex.X i))
    exact ModuleCat.projective_of_categoryTheory_projective _
  iso := (P.baseChangeIso f).symm

end DerivedCategory.Connective

open DerivedCategory.Connective

namespace TauCeti.DerivedDeRham

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  (n : ℕ) (X : Connective (ModuleCat.{u} R))

/-- Derived exterior powers commute with arbitrary base change on the connective
derived category. -/
def connectiveExteriorPowerBaseChangeIso :
    (derivedExtendScalars.{u, w, w'} f).obj
      ((ModuleCat.exteriorPower.functor.{u} R n).connectiveDoldPuppe.obj X) ≅
    (ModuleCat.exteriorPower.functor.{u} S n).connectiveDoldPuppe.obj ((baseChange f).obj X) :=
  exteriorPowerBaseChangeIso f n (resolution X).complex ≪≫
    (((resolution X).baseChange f).doldPuppeIso (ModuleCat.exteriorPower.functor.{u} S n)).symm

/-- Derived divided powers commute with arbitrary base change on the connective
derived category. -/
def connectiveDividedPowerBaseChangeIso :
    (derivedExtendScalars.{u, w, w'} f).obj
      ((ModuleCat.dividedPower.functor.{u} R n).connectiveDoldPuppe.obj X) ≅
    (ModuleCat.dividedPower.functor.{u} S n).connectiveDoldPuppe.obj ((baseChange f).obj X) :=
  dividedPowerBaseChangeIso f n (resolution X).complex ≪≫
    (((resolution X).baseChange f).doldPuppeIso (ModuleCat.dividedPower.functor.{u} S n)).symm

/-- Derived symmetric powers commute with arbitrary base change on the connective
derived category. -/
def connectiveSymmetricPowerBaseChangeIso :
    (derivedExtendScalars.{u, w, w'} f).obj
      ((ModuleCat.symmetricPower.functor.{u} R n).connectiveDoldPuppe.obj X) ≅
    (ModuleCat.symmetricPower.functor.{u} S n).connectiveDoldPuppe.obj ((baseChange f).obj X) :=
  symmetricPowerBaseChangeIso f n (resolution X).complex ≪≫
    (((resolution X).baseChange f).doldPuppeIso (ModuleCat.symmetricPower.functor.{u} S n)).symm

end TauCeti.DerivedDeRham
