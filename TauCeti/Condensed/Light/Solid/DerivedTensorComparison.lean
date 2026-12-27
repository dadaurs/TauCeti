/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Reflection
public import TauCeti.CategoryTheory.Monoidal.LaxCurriedTensor
public import TauCeti.CategoryTheory.Sites.Monoidal.KFlat
public import TauCeti.Condensed.Light.Solid.DerivedTensor
public import TauCeti.Condensed.Light.Solid.Reflection

import TauCeti.Algebra.Homology.DerivedCategory.ProjectiveGenerator
import TauCeti.Condensed.Light.NullSequence.Flat
import TauCeti.Condensed.Light.Solid.DerivedComparison
import TauCeti.Condensed.Light.Solid.DerivedInternalHom
import TauCeti.Condensed.Light.Solid.Flat
import TauCeti.Condensed.Light.Solid.Separator
import TauCeti.Condensed.Light.Solid.Tensor
import TauCeti.Condensed.Light.Solid.Unbounded

/-!
# Derived solidification is compatible with derived tensor products

Let `R` be a quotient of `ℤ`, and let `G` be a left adjoint of the functor from the derived category
of light solid `R`-modules to the derived category of light condensed `R`-modules. The lax monoidal
structure of the inclusion induces natural morphisms `G(X ⊗ᴸ Y) ⟶ G(X) ⊗ᴸ G(Y)`, where the target is
the derived solid tensor product. We show that they are isomorphisms
(`TauCeti.isIso_reflectionTensorComparison_lightSolid`). Thus the derived solid tensor product is
computed by derived solidification of the derived tensor product of light condensed modules. We also
show that `G` preserves the tensor unit
(`TauCeti.isIso_homEquiv_symm_singleFunctor_map_ε_lightSolid`). See
Clausen–Scholze, *Lectures on Condensed Mathematics*, Theorem 6.2, and Rodríguez Camargo, *Notes on
Solid Geometry*, [Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1).

The derived internal Hom into a derived light solid complex is derived light solid, so the morphisms
inverted by `G` are closed under derived tensor products. This reduces the statement to shifts of
the generator `∏_ℕ R`. There it follows from the comparison of `∏_ℕ R` with the null-sequence module
`N`, the isomorphism `N ⊗ N ≅ N`, and the flatness of both modules.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory DerivedCategory

namespace TauCeti

variable {R : Type u} [CommRing R]

variable [HasDerivedCategory.{u} (LightCondMod.{u} R)]

/-- Placed in any degree, the null sequence of unit vectors is local for the derived light solid
complexes. -/
private lemma isLocal_singleFunctor_map_nullSeqToPi (hR : Function.Surjective (Int.cast : ℤ → R))
    (n : ℤ) : IsDerivedLightSolid.isLocal
      ((singleFunctor (LightCondMod R) n).map (nullSeqToPi R)) :=
  fun _ hZ ↦ singleFunctor_map_nullSeqToPi_comp_bijective hR hZ n

/-- The composite `N ⊗ N ⟶ ∏_ℕ R ⊗ ∏_ℕ R ⟶ ∏_ℕ R ⊗■ ∏_ℕ R`, placed in any degree, is local for the
derived light solid complexes, where `N` is the null-sequence module. -/
private lemma isLocal_singleFunctor_map_tensorHom_nullSeqToPi_comp_μ
    (hR : Function.Surjective (Int.cast : ℤ → R)) (n : ℤ) : IsDerivedLightSolid.isLocal
      ((singleFunctor (LightCondMod R) n).map ((nullSeqToPi R ⊗ₘ nullSeqToPi R) ≫
        Functor.LaxMonoidal.μ (IsLightSolid (R := R)).ι (lightSolidPi R) (lightSolidPi R))) := by
  have h := tensorHom_nullSeqToPi_comp_μ_comp_lightSolidPiTensorIso_hom_hom hR
  rw [← IsDerivedLightSolid.isLocal.cancel_right_of_respectsIso _
    ((singleFunctor (LightCondMod R) n).map
      ((IsLightSolid (R := R)).ι.mapIso (lightSolidPiTensorIso hR)).hom),
    ← Functor.map_comp]
  refine (iff_of_eq (congrArg (fun f ↦ IsDerivedLightSolid.isLocal
    ((singleFunctor (LightCondMod R) n).map f)) ((Category.assoc _ _ _).trans h))).2 ?_
  rw [Functor.map_comp]
  exact (IsDerivedLightSolid.isLocal.cancel_left_of_respectsIso _ _).2
    (isLocal_singleFunctor_map_nullSeqToPi hR n)

/-- The functors `- ⊗ᴸ X` have right adjoints that preserve the derived light solid complexes. -/
private lemma exists_adjunction_derivedTensor (X : DerivedCategory (LightCondMod.{u} R)) :
    ∃ H, Nonempty ((derivedTensor (LightCondMod R)).flip.obj X ⊣ H) ∧
      ∀ Z, IsDerivedLightSolid Z → IsDerivedLightSolid (H.obj Z) :=
  let a := (Adjunction.ofIsLeftAdjoint ((derivedTensor (LightCondMod R)).obj X)).ofNatIsoLeft
    ((derivedTensorBraiding _).app X)
  ⟨_, ⟨a⟩, fun _ hZ ↦ isDerivedLightSolid_obj_of_adjunction a hZ⟩

variable [HasDerivedCategory.{u} (IsLightSolid (R := R)).FullSubcategory]
  [(CochainComplex.KFlat.localizerMorphism
    (IsLightSolid (R := R)).FullSubcategory).IsLeftDerivabilityStructure]

/-- The comparison `(∏_ℕ R)[i] ⊗ᴸ (∏_ℕ R)[j] ⟶ (∏_ℕ R)[i] ⊗ᴸ■ (∏_ℕ R)[j]` is local for the derived
light solid complexes. -/
private lemma isLocal_mapDerivedTensorComparison_lightSolidPi
    (hR : Function.Surjective (Int.cast : ℤ → R)) (i j : ℤ) :
    IsDerivedLightSolid.isLocal
      ((((IsLightSolid (R := R)).ι.mapDerivedTensorComparison (NatTrans.mapCochainTensor
        (Functor.LaxMonoidal.μNatTrans (IsLightSolid (R := R)).ι))).app
          ((singleFunctor _ i).obj (lightSolidPi R))).app
            ((singleFunctor _ j).obj (lightSolidPi R))) := by
  have : PreservesFiniteLimits (tensorLeft (lightSolidPi R)) :=
    have := preservesFiniteLimits_tensorLeft_unitPower_lightSolid hR ℕ
    preservesFiniteLimits_of_natIso ((tensoringLeft _).mapIso (lightSolidPiIso R).symm)
  exact Functor.isLocal_mapDerivedTensorComparison_single (IsLightSolid (R := R)).ι
    exists_adjunction_derivedTensor (Functor.LaxMonoidal.μNatTrans (IsLightSolid (R := R)).ι)
    (M := lightSolidPi R) (N := nullSeq R) (nullSeqToPi R)
    (isLocal_singleFunctor_map_nullSeqToPi hR)
    (isLocal_singleFunctor_map_tensorHom_nullSeqToPi_comp_μ hR) i j

/-- **Derived solidification is compatible with derived tensor products.** Let `R` be a quotient of
`ℤ`. For every left adjoint `G` of the functor on derived categories induced by the inclusion of the
light solid modules, the natural morphism `G(X ⊗ᴸ Y) ⟶ G(X) ⊗ᴸ G(Y)`, induced by the lax monoidal
structure of the inclusion, is an isomorphism. -/
theorem isIso_reflectionTensorComparison_lightSolid
    (hR : Function.Surjective (Int.cast : ℤ → R))
    {G : DerivedCategory (LightCondMod.{u} R) ⥤
      DerivedCategory (IsLightSolid (R := R)).FullSubcategory}
    (b : G ⊣ (IsLightSolid (R := R)).ι.mapDerivedCategory) :
    IsIso ((IsLightSolid (R := R)).ι.reflectionTensorComparison
      (NatTrans.mapCochainTensor
        (Functor.LaxMonoidal.μNatTrans (IsLightSolid (R := R)).ι)) b) := by
  have := full_mapDerivedCategory_lightSolid hR
  have := faithful_mapDerivedCategory_lightSolid hR
  have := projective_lightSolidPi hR
  have hι := essImage_mapDerivedCategory_lightSolid hR
  refine Functor.isIso_reflectionTensorComparison _ _ b
    (by rw [hι]; exact exists_adjunction_derivedTensor)
    (isDetecting_singleFunctor_obj _ (isSeparator_lightSolidPi hR)) ?_
  rintro _ _ ⟨i⟩ ⟨j⟩
  rw [hι]
  exact isLocal_mapDerivedTensorComparison_lightSolidPi hR i j

omit [(CochainComplex.KFlat.localizerMorphism
  (IsLightSolid (R := R)).FullSubcategory).IsLeftDerivabilityStructure] in
/-- **Derived solidification preserves the tensor unit.** Let `R` be a quotient of `ℤ`. For every
left adjoint `G` of the functor on derived categories induced by the inclusion of the light solid
modules, the morphism `G(𝟙[0]) ⟶ 𝟙[0]` corresponding to the unit morphism of the inclusion is an
isomorphism. -/
theorem isIso_homEquiv_symm_singleFunctor_map_ε_lightSolid
    (hR : Function.Surjective (Int.cast : ℤ → R))
    {G : DerivedCategory (LightCondMod.{u} R) ⥤
      DerivedCategory (IsLightSolid (R := R)).FullSubcategory}
    (b : G ⊣ (IsLightSolid (R := R)).ι.mapDerivedCategory) :
    IsIso ((b.homEquiv _ _).symm ((singleFunctor (LightCondMod R) 0).map
      (Functor.LaxMonoidal.ε (IsLightSolid (R := R)).ι) ≫
        ((IsLightSolid (R := R)).ι.mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ _))) := by
  have := full_mapDerivedCategory_lightSolid hR
  have := faithful_mapDerivedCategory_lightSolid hR
  rw [Adjunction.homEquiv_counit]
  infer_instance

end TauCeti
