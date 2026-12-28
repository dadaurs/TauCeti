/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import TauCeti.Algebra.Category.ModuleCat.DividedPower.LowDegree
public import TauCeti.Algebra.Category.ModuleCat.SymmetricPower.Basic
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.DerivedComparison
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.DecalageLine
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Derived exterior, symmetric and divided powers of connective complexes

All three operations are obtained by applying the ordinary functor to a simplicial
projective representative. They take values in cohomological degrees at most zero.
The shift convention is `M[n]` for a module in degree `-n`.
-/

public noncomputable section

universe u w

open CategoryTheory DerivedCategory DerivedCategory.Connective

namespace DerivedCategory.Connective

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The object `M[n]` of the connective derived category. -/
@[expose]
def shifted (M : C) (n : ℕ) : Connective C :=
  ⟨(singleFunctor C (-(n : ℤ))).obj M,
    ⟨((HomologicalComplex.single C (.down ℕ) n).obj M).extend ComplexShape.embeddingDownNat,
      (ofChainsSingleIso M n).symm, inferInstance⟩⟩

/-- A shifted projective object is represented by the corresponding single complex. -/
@[expose]
def shiftedResolution (M : C) [Projective M] (n : ℕ) : Resolution (shifted M n) where
  complex := (HomologicalComplex.single C (.down ℕ) n).obj M
  projective _ := inferInstance
  iso := ofChainsSingleIso M n

/-- Evaluation on a projective in degree zero recovers the ordinary functor. -/
def projectiveIso {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    [EnoughProjectives C] (F : C ⥤ D) (M : C) [Projective M] :
    F.connectiveDoldPuppe.obj (shifted M 0) ≅ (singleFunctor D 0).obj (F.obj M) :=
  (shiftedResolution M 0).doldPuppeIso F ≪≫
    (F.doldPuppeFunctorSingle₀HomotopyEquiv M).ofChainsIso ≪≫ ofChainsSingleIso (F.obj M) 0

end DerivedCategory.Connective

namespace TauCeti.DerivedDeRham

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Derived alternating powers on the connective derived category. -/
abbrev derivedExteriorPower (n : ℕ) :=
  (ModuleCat.exteriorPower.functor.{u} R n).connectiveDoldPuppe

/-- Derived divided powers on the connective derived category. -/
abbrev derivedDividedPower (n : ℕ) :=
  (ModuleCat.dividedPower.functor.{u} R n).connectiveDoldPuppe

/-- Derived symmetric powers on the connective derived category. -/
abbrev derivedSymmetricPower (n : ℕ) :=
  (ModuleCat.symmetricPower.functor.{u} R n).connectiveDoldPuppe

/-- The derived zeroth exterior power is naturally the constant ground ring. -/
def derivedExteriorPowerZeroIso : derivedExteriorPower R 0 ≅
    (Functor.const _).obj ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)) :=
  (connectiveDoldPuppeFunctor _ _).mapIso (ModuleCat.exteriorPower.natIso₀ R) ≪≫
    Functor.connectiveDoldPuppeConstIso _

/-- The derived first exterior power recovers the input complex naturally. -/
def derivedExteriorPowerOneIso : derivedExteriorPower R 1 ≅
    (TStructure.t (C := ModuleCat.{u} R) |>.le 0).ι :=
  (connectiveDoldPuppeFunctor _ _).mapIso (ModuleCat.exteriorPower.natIso₁ R) ≪≫
    Functor.connectiveDoldPuppeIdIso _

/-- The derived zeroth divided power is naturally the constant ground ring. -/
def derivedDividedPowerZeroIso : derivedDividedPower R 0 ≅
    (Functor.const _).obj ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)) :=
  (connectiveDoldPuppeFunctor _ _).mapIso (ModuleCat.dividedPower.natIso₀ R) ≪≫
    Functor.connectiveDoldPuppeConstIso _

/-- The derived first divided power recovers the input complex naturally. -/
def derivedDividedPowerOneIso : derivedDividedPower R 1 ≅
    (TStructure.t (C := ModuleCat.{u} R) |>.le 0).ι :=
  (connectiveDoldPuppeFunctor _ _).mapIso (ModuleCat.dividedPower.natIso₁ R) ≪≫
    Functor.connectiveDoldPuppeIdIso _

/-- The derived zeroth symmetric power is naturally the constant ground ring. -/
def derivedSymmetricPowerZeroIso : derivedSymmetricPower R 0 ≅
    (Functor.const _).obj ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)) :=
  (connectiveDoldPuppeFunctor _ _).mapIso
    (NatIso.ofComponents (G := (Functor.const _).obj (ModuleCat.of R R))
      (fun M ↦ ModuleCat.symmetricPower.iso₀ M)
      (fun f ↦ (ModuleCat.symmetricPower.iso₀_hom_naturality f).trans
        (Category.comp_id _).symm)) ≪≫
    Functor.connectiveDoldPuppeConstIso _

/-- The derived first symmetric power recovers the input complex naturally. -/
def derivedSymmetricPowerOneIso : derivedSymmetricPower R 1 ≅
    (TStructure.t (C := ModuleCat.{u} R) |>.le 0).ι :=
  (connectiveDoldPuppeFunctor _ _).mapIso
    (NatIso.ofComponents (G := 𝟭 _) (fun M ↦ ModuleCat.symmetricPower.iso₁ M)
      (fun f ↦ ModuleCat.symmetricPower.iso₁_hom_naturality f)) ≪≫
    Functor.connectiveDoldPuppeIdIso _

/-- Integral décalage on the free line, in cohomological degree `-n`. -/
def derivedExteriorPowerShiftedLineIso (n : ℕ) :
    (derivedExteriorPower R n).obj (shifted (ModuleCat.of R R) 1) ≅
      (singleFunctor (ModuleCat R) (-(n : ℤ))).obj ((ModuleCat.of R R).dividedPower n) :=
  (shiftedResolution (ModuleCat.of R R) 1).doldPuppeIso (ModuleCat.exteriorPower.functor R n) ≪≫
    (AlgebraicTopology.DoldKan.SingleOne.exteriorLineDecalage R n).ofChainsIso ≪≫
      ofChainsSingleIso _ n

end TauCeti.DerivedDeRham
