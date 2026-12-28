/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.ExteriorDecalage
public import TauCeti.RingTheory.DividedPowerAlgebra.LowDegree
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Const

/-!
# Exterior décalage on a free line and in weights zero and one

The identification on a free line combines the ordered determinant on the normalized
complex with the basis element `γₙ(1)` of the divided powers. It is integral in all
weights. In weights zero and one we use the constant and additive comparisons
for Dold–Puppe, valid on the strict model for all modules.
-/

public noncomputable section

universe u

open CategoryTheory Limits HomologicalComplex DividedPowerAlgebra
open scoped DoldKan

namespace AlgebraicTopology.DoldKan.SingleOne

variable (R : Type u) [CommRing R]

/-- Exterior décalage for a shifted free line in all weights, as a chain homotopy
equivalence. The determinant of the ordered coordinates corresponds to `γₙ(1)`. -/
def exteriorLineDecalage (n : ℕ) :
    HomotopyEquiv K[exterior (ModuleCat.of R R) n]
      ((single (ModuleCat R) (ComplexShape.down ℕ) n).obj
        (ModuleCat.of R (homogeneousSubmodule (R := R) (M := R) n))) :=
  (exteriorLineHomotopyEquiv R n).trans (HomotopyEquiv.ofIso
    ((single (ModuleCat R) (ComplexShape.down ℕ) n).mapIso
      (homogeneousSelfEquiv R n).symm.toModuleIso))

/-- Exterior décalage in weight zero for the strict model of any shifted module. -/
def exteriorZeroDecalage (M : ModuleCat.{u} R) :
    HomotopyEquiv K[exterior M 0]
      ((single (ModuleCat R) (ComplexShape.down ℕ) 0).obj
        (ModuleCat.of R (homogeneousSubmodule (R := R) (M := M) 0))) :=
  let L := (single (ModuleCat R) (ComplexShape.down ℕ) 1).obj M
  (HomotopyEquiv.ofIso (((doldPuppe (ModuleCat R) (ModuleCat R)).mapIso
    (ModuleCat.exteriorPower.natIso₀ R)).app L)).trans <|
    (Functor.doldPuppeFunctorConstHomotopyEquiv (ModuleCat.of R R) L).trans <|
      HomotopyEquiv.ofIso ((single (ModuleCat R) (ComplexShape.down ℕ) 0).mapIso
        (homogeneousZeroEquiv R M).symm.toModuleIso)

/-- Exterior décalage in weight one for the strict model of any shifted module. -/
def exteriorOneDecalage (M : ModuleCat.{u} R) :
    HomotopyEquiv K[exterior M 1]
      ((single (ModuleCat R) (ComplexShape.down ℕ) 1).obj
        (ModuleCat.of R (homogeneousSubmodule (R := R) (M := M) 1))) :=
  let L := (single (ModuleCat R) (ComplexShape.down ℕ) 1).obj M
  (HomotopyEquiv.ofIso (((doldPuppe (ModuleCat R) (ModuleCat R)).mapIso
    (ModuleCat.exteriorPower.natIso₁ R)).app L)).trans <|
    ((𝟭 (ModuleCat R)).doldPuppeFunctorAdditiveHomotopyEquiv L).trans <|
      HomotopyEquiv.ofIso ((single (ModuleCat R) (ComplexShape.down ℕ) 1).mapIso
        (homogeneousOneEquiv R M).symm.toModuleIso)

end AlgebraicTopology.DoldKan.SingleOne
