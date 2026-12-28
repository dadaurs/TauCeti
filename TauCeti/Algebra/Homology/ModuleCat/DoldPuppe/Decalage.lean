/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DoldPuppe.Powers

/-!
# Exterior décalage in the connective derived category

The cohomological shift by a nonnegative integer preserves connectivity.
We compare the two derived power functors after shifting in weights zero and
one on the entire connective category and in every weight on the free line.
-/

public noncomputable section

universe u w

open CategoryTheory DerivedCategory DerivedCategory.Connective

namespace DerivedCategory.Connective

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Suspension on the connective part of the canonical t-structure. -/
@[expose]
def suspension (X : Connective C) : Connective C :=
  ⟨X.obj⟦(1 : ℤ)⟧, by
    have : X.obj.IsLE 0 := ⟨X.property⟩
    have := TStructure.t.isLE_shift X.obj 0 1 (-1)
    exact (TStructure.t.isLE_of_le (X.obj⟦(1 : ℤ)⟧) (-1) 0).le⟩

/-- Suspension carries a discrete object to the single complex in degree `-1`. -/
def suspensionShiftedZeroIso (M : C) :
    suspension (shifted M 0) ≅ shifted M 1 :=
  ObjectProperty.isoMk _ (((singleFunctors C).shiftIso 1 (-1) 0 (by decide)).app M)

end DerivedCategory.Connective

namespace TauCeti.DerivedDeRham

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (X : Connective (ModuleCat.{u} R))

/-- Exterior décalage in weight zero on every connective object. -/
def exteriorDecalageZero :
    (derivedExteriorPower R 0).obj (suspension X) ≅
      ((derivedDividedPower R 0).obj X)⟦(0 : ℤ)⟧ :=
  (derivedExteriorPowerZeroIso R).app _ ≪≫ (derivedDividedPowerZeroIso R).symm.app X ≪≫
    (shiftFunctorZero _ ℤ).symm.app _

/-- Exterior décalage in weight one on every connective object. -/
def exteriorDecalageOne :
    (derivedExteriorPower R 1).obj (suspension X) ≅
      ((derivedDividedPower R 1).obj X)⟦(1 : ℤ)⟧ :=
  (derivedExteriorPowerOneIso R).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso ((derivedDividedPowerOneIso R).symm.app X)

/-- The derived exterior power of the suspension of the ground ring is the
shifted derived divided power, over an arbitrary commutative ring. -/
def exteriorDecalageLine (n : ℕ) :
    (derivedExteriorPower R n).obj (suspension (shifted (ModuleCat.of R R) 0)) ≅
      ((derivedDividedPower R n).obj (shifted (ModuleCat.of R R) 0))⟦(n : ℤ)⟧ :=
  (derivedExteriorPower R n).mapIso (suspensionShiftedZeroIso _) ≪≫
    derivedExteriorPowerShiftedLineIso R n ≪≫
    ((singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0 (by simp)).symm.app _ ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso
      (projectiveIso (ModuleCat.dividedPower.functor R n) (ModuleCat.of R R)).symm

end TauCeti.DerivedDeRham
