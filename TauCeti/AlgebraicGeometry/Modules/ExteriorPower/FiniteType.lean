/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul.Epi
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.AlgebraicGeometry.Modules.FiniteType

/-!
# Exterior powers of modules of finite type

The exterior powers of an `𝒪_X`-module of finite type on a scheme `X` are of finite type
(`AlgebraicGeometry.Scheme.Modules.isFiniteType_exteriorPower`). This is an induction on the
degree: `⋀⁰ M` is the structure sheaf, and `⋀ⁿ⁺¹ M` is a quotient of `⋀ⁿ M ⊗ ⋀¹ M` through the
exterior multiplication (`SheafOfModules.epi_exteriorPowerMul`), where `⋀¹ M` is `M`.

## References

* [The Stacks Project, Section 17.21, Symmetric and exterior
  powers](https://stacks.math.columbia.edu/tag/01CF)
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Exterior powers of modules of finite type are of finite type.** -/
instance isFiniteType_exteriorPower (n : ℕ) (M : X.Modules) [M.IsFiniteType] :
    ((exteriorPower n).obj M).IsFiniteType := by
  induction n with
  | zero =>
    exact .of_iso (R := X.ringCatSheaf) (M := 𝟙_ X.Modules)
      ((SheafOfModules.exteriorPowerZeroIso X.sheaf).app M).symm
  | succ n ih =>
    have : ((exteriorPower 1).obj M).IsFiniteType :=
      .of_iso (R := X.ringCatSheaf) (M := M)
        ((SheafOfModules.exteriorPowerOneIso X.sheaf).app M).symm
    -- the multiplication is a morphism of `SheafOfModules X.ringCatSheaf`, which is `X.Modules`
    -- only after unfolding `Scheme.sheaf`, so its source and its instance are given by hand
    have : Epi (C := X.Modules) (SheafOfModules.exteriorPowerMul (R := X.sheaf) M n 1) :=
      SheafOfModules.epi_exteriorPowerMul (R := X.sheaf) M n 1
    exact isFiniteType_of_epi (M := (exteriorPower n).obj M ⊗ (exteriorPower 1).obj M)
      (SheafOfModules.exteriorPowerMul (R := X.sheaf) M n 1)

end AlgebraicGeometry.Scheme.Modules
