/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Single
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
public import TauCeti.Condensed.Light.Solid.UnitPower

import TauCeti.Algebra.Homology.Monoidal.KFlat.Separator
import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
import TauCeti.Condensed.Light.Solid.Flat
import TauCeti.Condensed.Light.Solid.Separator

/-!
# The derived solid tensor product of countable products

Let `R` be a quotient of `ℤ`. The light solid module `∏_ℕ R` is a flat separator, so every unbounded
complex of light solid `R`-modules has a K-flat resolution
(`TauCeti.isLeftDerivabilityStructure_kFlat_lightSolid`), and the derived solid tensor product
`TauCeti.derivedTensor` exists on the unbounded derived category of light solid modules. For the
integers this is an instance.

For countable types `I` and `J` the map `(∏_I R) ⊗ᴸ (∏_J R) ⟶ ∏_(I × J) R` induced by the
projections, `TauCeti.derivedTensorUnitPower`, is an isomorphism, where a module is viewed as a
complex concentrated in one degree (`TauCeti.isIso_derivedTensorUnitPower_lightSolid`). This is
Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4(13)](https://arxiv.org/abs/2603.03012v1), for countable products. More generally the
derived tensor product of `∏_I R` with a light solid module has no higher homology
(`TauCeti.torAmplitude_singleFunctor_obj_unitPower`).

The coefficients satisfy `Function.Surjective (Int.cast : ℤ → R)`. The definition of the derived
tensor product needs the K-flat derivability structure as an instance. For coefficients other than
the integers it is supplied by the theorem above.
-/

public section

noncomputable section

universe u

open CategoryTheory Category Limits MonoidalCategory LightCondensed DerivedCategory

namespace TauCeti

variable {R : Type u} [CommRing R]

local notation "Solid" => ObjectProperty.FullSubcategory (IsLightSolid (R := R))

/-- **K-flat resolutions of light solid modules.** Let `R` be a quotient of `ℤ`. The inclusion of
K-flat complexes of light solid `R`-modules into all complexes is a left derivability structure with
respect to quasi-isomorphisms. In particular the derived solid tensor product
`TauCeti.derivedTensor` exists. -/
theorem isLeftDerivabilityStructure_kFlat_lightSolid
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (CochainComplex.KFlat.localizerMorphism Solid).IsLeftDerivabilityStructure := by
  have := preservesFiniteLimits_tensorLeft_unitPower_lightSolid hR ℕ
  exact CochainComplex.KFlat.isLeftDerivabilityStructure_localizerMorphism_of_isSeparator.{u}
    (IsSeparator.of_iso (isSeparator_lightSolidPi hR) (lightSolidPiIso R))

/-- The K-flat left derivability structure for light solid abelian groups. -/
instance isLeftDerivabilityStructure_kFlat_lightSolid_int :
    (CochainComplex.KFlat.localizerMorphism
      (IsLightSolid (R := ULift.{u} ℤ)).FullSubcategory).IsLeftDerivabilityStructure :=
  isLeftDerivabilityStructure_kFlat_lightSolid fun x ↦ ⟨x.down, by ext; simp⟩

variable [(CochainComplex.KFlat.localizerMorphism
    (IsLightSolid (R := R)).FullSubcategory).IsLeftDerivabilityStructure]
  [HasDerivedCategory (IsLightSolid (R := R)).FullSubcategory]
  (hR : Function.Surjective (Int.cast : ℤ → R))
  (I J : Type*) [Countable I] [Countable J] (i j : ℤ)

include hR
/-- A countable product of copies of the coefficients has Tor amplitude `[0, 0]`: its derived tensor
product with a light solid module is concentrated in degree `0`. -/
theorem torAmplitude_singleFunctor_obj_unitPower :
    torAmplitude Solid 0 0 ((singleFunctor Solid 0).obj (unitPower Solid I)) :=
  have := preservesFiniteLimits_tensorLeft_unitPower_lightSolid hR I
  torAmplitude_singleFunctor_obj_of_flat _ 0

/-- **The derived solid tensor product of countable products.** Let `R` be a quotient of `ℤ` and let
`I` and `J` be countable types. The map `(∏_I R)[i] ⊗ᴸ (∏_J R)[j] ⟶ (∏_(I × J) R)[i + j]` induced by
the projections is an isomorphism. -/
theorem isIso_derivedTensorUnitPower_lightSolid :
    IsIso (derivedTensorUnitPower Solid I J i j) :=
  have := preservesFiniteLimits_tensorLeft_unitPower_lightSolid hR I
  have := isIso_unitPowerTensor_lightSolid hR I J
  isIso_derivedTensorUnitPower Solid I J i j

end TauCeti
