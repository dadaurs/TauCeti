/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Derived

import Mathlib.Condensed.Light.AB
import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
import TauCeti.Algebra.Homology.DerivedCategory.IsoLocusReflection
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
import TauCeti.CategoryTheory.Monoidal.Mod.CofreeComonad
import TauCeti.CategoryTheory.ObjectProperty.ReflectiveLimits
import TauCeti.Condensed.Light.NullSequence.InternalHom
import TauCeti.Condensed.Light.NullSequence.Monoid
import TauCeti.Condensed.Light.Solid.Reflection

/-!
# Derived light solidification

The inclusion of the derived light solid objects into the derived category of light condensed
`R`-modules has a left adjoint, the derived solidification.

The null-sequence module `nullSeq R` is a monoid object, with the products `eᵢ * eⱼ = eᵢ₊ⱼ` on its
generators. Internal Hom out of it is an exact functor that preserves coproducts, and it is a
comonad by the unit and the multiplication. An object is derived solid if the difference `1 - σ*`
is invertible on it, where the shift `σ : eₙ ↦ eₙ₊₁` commutes with the multiplications. Hence the
theorem is an instance of `TauCeti.isRightAdjoint_ι_isoLocus_mapDerivedCategory`, which inverts
such an endomorphism by a countable telescope. In particular the proof does not use that the free
modules on light profinite sets are compact in the derived category.

## Main results

* `TauCeti.isRightAdjoint_ι_isDerivedLightSolid`: the inclusion of the derived light solid objects
  has a left adjoint.
* `TauCeti.isRightAdjoint_ι_homology_isLightSolid`: the same statement for the objects whose
  cohomology modules are light solid.
* `TauCeti.isClosedUnderLimitsOfShape_isDerivedLightSolid` and
  `TauCeti.isClosedUnderCoproducts_isDerivedLightSolid`: the derived light solid objects are closed
  under limits and small coproducts.

## References

* J. E. Rodríguez Camargo, *Notes on Solid Geometry*, arXiv:2603.03012v1 (2026), Theorem 3.2.4.
-/

public section

universe w u

open CategoryTheory Limits LightCondensed LightCondMod DerivedCategory MonoidalCategory

namespace TauCeti

variable (R : Type u) [CommRing R]

section Abelian

/-- The difference on the outer variable is compatible with the comultiplication. -/
private lemma ihomComul_app_comp_lightSolidDifference (M : LightCondMod.{u} R) :
    (ihomComul (nullSeq R)).app M ≫ lightSolidDifference ((ihom (nullSeq R)).obj M) =
      lightSolidDifference M ≫ (ihomComul (nullSeq R)).app M := by
  have h := ihomComul_app_comp_pre_app (whiskerLeft_nullShift_comp_mul R) M
  rw [lightSolidDifference_def, lightSolidDifference_def, Preadditive.comp_sub,
    Preadditive.sub_comp, h]
  simp

/-- The difference on the inner variable is compatible with the comultiplication. -/
private lemma ihomComul_app_comp_map_lightSolidDifference (M : LightCondMod.{u} R) :
    (ihomComul (nullSeq R)).app M ≫ (ihom (nullSeq R)).map (lightSolidDifference M) =
      lightSolidDifference M ≫ (ihomComul (nullSeq R)).app M := by
  have h := ihomComul_app_comp_map_pre_app (nullShift_whiskerRight_comp_mul R) M
  rw [lightSolidDifference_def, Functor.map_sub, Preadditive.comp_sub,
    Preadditive.sub_comp, h]
  simp

end Abelian

variable [HasDerivedCategory.{w} (LightCondMod.{u} R)]

/-- **Derived solidification.** The inclusion of the derived light solid objects into the derived
category of light condensed modules has a left adjoint. -/
theorem isRightAdjoint_ι_isDerivedLightSolid :
    (IsDerivedLightSolid (R := R)).ι.IsRightAdjoint := by
  have : HasColimitsOfSize.{u, u} (LightCondMod.{u} R) :=
    IsGrothendieckAbelian.hasColimits (LightCondMod.{u} R)
  have : HasColimitsOfShape (Discrete (ULift.{u} ℕ)) (LightCondMod.{u} R) :=
    HasColimitsOfSize.has_colimits_of_shape _
  have : HasColimitsOfShape (Discrete ℕ) (LightCondMod.{u} R) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have : PreservesColimitsOfShape (Discrete ℕ) (ihom (nullSeq R)) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) _
  have h : IsDerivedLightSolid (R := R) =
      NatTrans.isoLocus (NatTrans.mapDerivedCategory (lightSolidDifferenceNatTrans R)) := by
    ext K
    rw [isDerivedLightSolid_iff, NatTrans.isoLocus_iff]
  rw [h]
  exact isRightAdjoint_ι_isoLocus_mapDerivedCategory
    (ihomComul_app_comp_ihomCounit_app (nullSeq R))
    (ihomComul_app_comp_map_ihomCounit_app (nullSeq R))
    (fun M ↦ by simpa only [lightSolidDifferenceNatTrans_app] using
      ihomComul_app_comp_lightSolidDifference R M)
    (fun M ↦ by simpa only [lightSolidDifferenceNatTrans_app] using
      ihomComul_app_comp_map_lightSolidDifference R M)

/-- The inclusion of the objects whose cohomology modules are light solid into the derived category
of light condensed modules has a left adjoint. -/
theorem isRightAdjoint_ι_homology_isLightSolid :
    (ObjectProperty.ι fun K : DerivedCategory (LightCondMod.{u} R) ↦
      ∀ n : ℤ, IsLightSolid ((homologyFunctor (LightCondMod.{u} R) n).obj K)).IsRightAdjoint := by
  have h : IsDerivedLightSolid (R := R) = fun K ↦
      ∀ n : ℤ, IsLightSolid ((homologyFunctor (LightCondMod.{u} R) n).obj K) :=
    funext fun K ↦ propext (isDerivedLightSolid_iff_isLightSolid_homology K)
  exact h ▸ isRightAdjoint_ι_isDerivedLightSolid R

/-- The derived light solid objects are closed under all limits that exist in the derived category,
in particular under products. -/
theorem isClosedUnderLimitsOfShape_isDerivedLightSolid (J : Type*) [Category* J] :
    (IsDerivedLightSolid (R := R)).IsClosedUnderLimitsOfShape J := by
  have := isRightAdjoint_ι_isDerivedLightSolid R
  exact ObjectProperty.isClosedUnderLimitsOfShape_of_isRightAdjoint_ι _ J

/-- The derived light solid objects are closed under small coproducts. -/
theorem isClosedUnderCoproducts_isDerivedLightSolid (J : Type u) :
    (IsDerivedLightSolid (R := R)).IsClosedUnderColimitsOfShape (Discrete J) := by
  have : HasColimitsOfSize.{u, u} (LightCondMod.{u} R) :=
    IsGrothendieckAbelian.hasColimits (LightCondMod.{u} R)
  have : HasColimitsOfShape (Discrete J) (LightCondMod.{u} R) :=
    HasColimitsOfSize.has_colimits_of_shape _
  have : HasExactColimitsOfShape (Discrete J) (LightCondMod.{u} R) := inferInstance
  have : (IsLightSolid (R := R)).IsClosedUnderColimitsOfShape (Discrete J) := inferInstance
  rw [isDerivedLightSolid_eq_homologyIn]
  infer_instance

end TauCeti
