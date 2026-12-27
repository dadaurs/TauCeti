/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.UnitPower

import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import Mathlib.Condensed.Light.AB
import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
import TauCeti.CategoryTheory.Monoidal.UnitPowerFlat
import TauCeti.Condensed.Light.Solid.ProductKernel
import TauCeti.Condensed.Light.Solid.Separator

/-!
# Flatness of countable products in light solid modules

Let `R` be a quotient of `ℤ`. For every countable type `I` the light solid module `∏_I R` is flat
for the solid tensor product: tensoring with it is exact
(`TauCeti.preservesFiniteLimits_tensorLeft_unitPower_lightSolid`). See Rodríguez Camargo, *Notes on
Solid Geometry*, [Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1).

The module `∏_ℕ R` is a finitely presentable separator, so it is enough to consider the kernels of
its endomorphisms. Such a kernel is a quotient of `∏_ℕ R` (`TauCeti.exists_exact_pi_endomorphism`),
and on maps between countable products tensoring with `∏_ℕ R` is the exact functor of countable
powers, by `TauCeti.isIso_unitPowerTensor_lightSolid`.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory LightCondensed

namespace TauCeti

variable {R : Type u} [CommRing R]

local notation "Solid" => ObjectProperty.FullSubcategory (@IsLightSolid R _)
local notation "ι" => ObjectProperty.ι (@IsLightSolid R _)

/-- Countable products of light solid modules are exact. -/
instance hasExactLimitsOfShape_nat_lightSolid : HasExactLimitsOfShape (Discrete ℕ) Solid :=
  HasExactLimitsOfShape.domain_of_functor _ ι

/-- The kernel of an endomorphism of a countable power of the coefficients is a quotient of that
power. -/
private lemma exists_exact_unitPower (hR : Function.Surjective (Int.cast : ℤ → R))
    (f : unitPower Solid ℕ ⟶ unitPower Solid ℕ) :
    ∃ (g : unitPower Solid ℕ ⟶ unitPower Solid ℕ) (w : g ≫ f = 0),
      (ShortComplex.mk g f w).Exact := by
  let e := lightSolidPiIso R
  obtain ⟨g, w, hg⟩ := exists_exact_pi_endomorphism hR (e.hom ≫ f ≫ e.inv).hom
  let g' : lightSolidPi R ⟶ lightSolidPi R := ObjectProperty.homMk g
  have w' : g' ≫ e.hom ≫ f ≫ e.inv = 0 := ObjectProperty.hom_ext _ w
  have hg' : (ShortComplex.mk g' _ w').Exact := (ShortComplex.exact_map_iff_of_faithful _ ι).1 hg
  have w'' : (e.inv ≫ g' ≫ e.hom) ≫ f = 0 := by
    rw [← cancel_mono e.inv]
    simpa using e.inv ≫= w'
  refine ⟨_, w'', (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk e e e ?_ ?_)).1 hg'⟩ <;> simp

/-- **Flatness of countable products.** Let `R` be a quotient of `ℤ` and let `I` be a countable
type. Tensoring with the product `∏_I R` is an exact functor on light solid modules. -/
theorem preservesFiniteLimits_tensorLeft_unitPower_lightSolid
    (hR : Function.Surjective (Int.cast : ℤ → R)) (I : Type*) [Countable I] :
    PreservesFiniteLimits (tensorLeft (unitPower Solid I)) := by
  have h : PreservesFiniteLimits (tensorLeft (unitPower Solid ℕ)) := by
    have := isFinitelyPresentable_lightSolidPi hR
    have : IsFinitelyPresentable.{u} (unitPower Solid ℕ) :=
      isCardinalPresentable_of_iso (lightSolidPiIso R) _
    have := isIso_unitPowerTensor_lightSolid hR ℕ ℕ
    exact preservesFiniteLimits_tensorLeft_unitPower_nat.{u}
      (IsSeparator.of_iso (isSeparator_lightSolidPi hR) (lightSolidPiIso R))
      (exists_exact_unitPower hR)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat I
  exact (ObjectProperty.preservesFiniteLimits.inverseImage (curriedTensor Solid)).prop_of_retract
    (unitPowerRetract Solid hf) h

end TauCeti
