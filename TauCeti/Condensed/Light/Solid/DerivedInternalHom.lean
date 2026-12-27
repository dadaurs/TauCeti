/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.AB
public import TauCeti.Algebra.Homology.DerivedCategory.InternalHom.Adjunction
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.CategoryTheory.Sites.Monoidal.KFlat
public import TauCeti.Condensed.Light.Solid.Derived
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.TensorLeft
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import TauCeti.Condensed.Light.NullSequence.Flat
import TauCeti.Condensed.Light.NullSequence.InternalHom

/-!
# Derived internal Hom into derived light solid complexes

Let `X` and `Z` be complexes of light condensed `R`-modules. If `Z` is derived light solid, then so
is the derived internal Hom `R𝓗om(X, Z)`. We prove this for every right adjoint of the derived
tensor product `- ⊗ᴸ X` (`TauCeti.isDerivedLightSolid_obj_of_adjunction`), and deduce it for
`TauCeti.derivedInternalHom` (`TauCeti.isDerivedLightSolid_derivedInternalHom`). Equivalently, the
complexes without morphisms to derived light solid complexes form a tensor ideal.

The proof uses that the null-sequence module `N` is flat, so that `N ⊗ -` commutes with `- ⊗ᴸ X`,
compatibly with the endomorphism `1 - shift` of `N`.

## References

* J. E. Rodríguez Camargo, *Notes on Solid Geometry*, arXiv:2603.03012v1 (2026), Theorem 3.2.4.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits LightCondensed LightCondMod DerivedCategory MonoidalCategory Opposite

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- The null-sequence difference on the internal Hom is precomposition with `1 - shift`. -/
private lemma lightSolidDifferenceNatTrans_eq_pre :
    lightSolidDifferenceNatTrans R = MonoidalClosed.pre (𝟙 (nullSeq R) - nullShift R) := by
  ext M : 2
  rw [lightSolidDifferenceNatTrans_app, lightSolidDifference_def, pre_sub_app,
    MonoidalClosed.pre_id, NatTrans.id_app]

variable [HasDerivedCategory.{u} (LightCondMod.{u} R)]

/-- **Derived internal Hom into a derived light solid complex.** Every right adjoint of the derived
tensor product `- ⊗ᴸ X` of light condensed modules preserves the derived light solid complexes. -/
theorem isDerivedLightSolid_obj_of_adjunction {X : DerivedCategory (LightCondMod.{u} R)}
    {H : DerivedCategory (LightCondMod.{u} R) ⥤ DerivedCategory (LightCondMod.{u} R)}
    (adj : (derivedTensor (LightCondMod.{u} R)).flip.obj X ⊣ H)
    {Z : DerivedCategory (LightCondMod.{u} R)} (hZ : IsDerivedLightSolid Z) :
    IsDerivedLightSolid (H.obj Z) := by
  rw [isDerivedLightSolid_iff] at hZ ⊢
  simp only [lightSolidDifferenceNatTrans_eq_pre] at hZ ⊢
  exact isIso_mapDerivedCategory_pre_app_obj _ adj hZ

/-- The derived internal Hom `R𝓗om(X, Z)` of light condensed modules is derived light solid if `Z`
is. -/
theorem isDerivedLightSolid_derivedInternalHom (X : DerivedCategory (LightCondMod.{u} R))
    {Z : DerivedCategory (LightCondMod.{u} R)} (hZ : IsDerivedLightSolid Z) :
    IsDerivedLightSolid (((derivedInternalHom (LightCondMod.{u} R)).obj (op X)).obj Z) := by
  let P : ObjectProperty (LightCondMod.{u} R) :=
    ObjectProperty.ofObj fun S : LightProfinite.{u} ↦ (free R).obj S.toCondensed
  have hP (G) (hG : P G) (K : CochainComplex (LightCondMod.{u} R) ℤ) (hK : K.Acyclic) :
      (((tensorRight G).mapHomologicalComplex _).obj K).Acyclic := by
    obtain ⟨S⟩ := hG
    exact hK.mapHomologicalComplex_tensorRight _
  exact isDerivedLightSolid_obj_of_adjunction
    ((derivedTensorInternalHomAdj (isDetecting_free R).isSeparating hP _
      (derivedTensorCounit (LightCondMod.{u} R)) X).ofNatIsoLeft
        ((derivedTensorBraiding (LightCondMod.{u} R)).app X)) hZ

end TauCeti
