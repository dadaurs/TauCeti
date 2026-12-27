/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.LeftDerivedAdjoint
public import TauCeti.Condensed.Light.Solid.Derived
public import TauCeti.Condensed.Light.Solid.Reflection

import TauCeti.Algebra.Homology.DerivedCategory.ProjectiveGenerator
import TauCeti.CategoryTheory.Limits.Preserves.FilteredCoproducts
import TauCeti.CategoryTheory.Presentable.Preadditive
import TauCeti.Condensed.Light.NullSequence.Projective
import TauCeti.Condensed.Light.Solid.DerivedReflection
import TauCeti.Condensed.Light.Solid.Projective
import TauCeti.Condensed.Light.Solid.Separator
import TauCeti.Condensed.Light.Solid.Unbounded

/-!
# The derived category of light solid modules

Let `R` be a quotient of `ℤ`, for instance the lifted integers. The inclusion of the light solid
`R`-modules into the light condensed `R`-modules is exact, so it induces a functor on unbounded
derived categories. We show that this functor is fully faithful
(`TauCeti.full_mapDerivedCategory_lightSolid`, `TauCeti.faithful_mapDerivedCategory_lightSolid`),
and that its essential image consists of the complexes all of whose cohomology modules are light
solid (`TauCeti.essImage_mapDerivedCategory_lightSolid`). This is Clausen–Scholze,
*Lectures on Condensed Mathematics*, Theorem 5.8, in the light setting.

It follows that the functor has a left adjoint, the derived solidification with values in complexes
of light solid modules (`TauCeti.isRightAdjoint_mapDerivedCategory_lightSolid`). Any such left
adjoint is the total left derived functor of the light solidification of modules
(`TauCeti.isLeftDerivedFunctor_derivedLightSolidification`).
-/

public section

universe u

open CategoryTheory Limits LightCondensed DerivedCategory Opposite

namespace TauCeti

variable {R : Type u} [CommRing R]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Homomorphisms out of the light solid module `∏_ℕ R` preserve coproducts. -/
private lemma preservesCoproducts_preadditiveCoyoneda_lightSolidPi
    (hR : Function.Surjective (Int.cast : ℤ → R)) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (lightSolidPi R))) := by
  have := isFinitelyPresentable_iff_preservesFilteredColimitsOfSize_preadditiveCoyoneda.{u, u + 1}.1
    (isFinitelyPresentable_lightSolidPi hR)
  exact preservesColimitsOfShape_discrete_of_finset _

/-- The inclusion of the light solid modules into the light condensed modules preserves
coproducts. -/
private lemma preservesCoproducts_ι_isLightSolid (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (IsLightSolid (R := R)).ι := by
  have : PreservesFilteredColimitsOfSize.{u, u} (IsLightSolid (R := R)).ι := ⟨inferInstance⟩
  exact preservesColimitsOfShape_discrete_of_finset _

/-- The essential image of the inclusion consists of the light solid modules. -/
private lemma essImage_ι_isLightSolid :
    (IsLightSolid (R := R)).ι.essImage = IsLightSolid := by
  rw [ObjectProperty.essImage_ι, ObjectProperty.isoClosure_eq_self]

variable [HasDerivedCategory.{u} (LightCondMod.{u} R)]
  [HasDerivedCategory.{u} (IsLightSolid (R := R)).FullSubcategory]

omit [HasDerivedCategory.{u} (IsLightSolid (R := R)).FullSubcategory] in
/-- The restriction along the null sequence of unit vectors is bijective on the morphisms from the
countable product to the complexes with light solid cohomology. -/
private lemma singleFunctor_map_nullSeqToPi_comp_bijective'
    (hR : Function.Surjective (Int.cast : ℤ → R)) (n : ℤ) (K : DerivedCategory (LightCondMod R))
    (hK : homologyIn (IsLightSolid (R := R)).ι.essImage K) :
    Function.Bijective fun f : (singleFunctor (LightCondMod R) n).obj
        ((IsLightSolid (R := R)).ι.obj (lightSolidPi R)) ⟶ K ↦
      (singleFunctor (LightCondMod R) n).map (nullSeqToPi R) ≫ f :=
  singleFunctor_map_nullSeqToPi_comp_bijective hR (by
    rwa [isDerivedLightSolid_eq_homologyIn, ← essImage_ι_isLightSolid]) n

/-- **The derived category of light solid modules embeds into that of light condensed modules.**
For a quotient `R` of `ℤ`, the functor on unbounded derived categories induced by the inclusion of
the light solid `R`-modules into the light condensed `R`-modules is full. -/
theorem full_mapDerivedCategory_lightSolid (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.mapDerivedCategory.Full :=
  have := projective_lightSolidPi hR
  have := preservesCoproducts_preadditiveCoyoneda_lightSolidPi hR
  have := preservesCoproducts_ι_isLightSolid (R := R)
  Functor.full_mapDerivedCategory_of_projective (isSeparator_lightSolidPi hR)
    (fun M ↦ nullSeqToPi_comp_bijective hR M.property)
    (singleFunctor_map_nullSeqToPi_comp_bijective' hR)

/-- For a quotient `R` of `ℤ`, the functor on unbounded derived categories induced by the inclusion
of the light solid `R`-modules into the light condensed `R`-modules is faithful. -/
theorem faithful_mapDerivedCategory_lightSolid (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.mapDerivedCategory.Faithful :=
  have := projective_lightSolidPi hR
  have := preservesCoproducts_preadditiveCoyoneda_lightSolidPi hR
  have := preservesCoproducts_ι_isLightSolid (R := R)
  Functor.faithful_mapDerivedCategory_of_projective (isSeparator_lightSolidPi hR)
    (fun M ↦ nullSeqToPi_comp_bijective hR M.property)
    (singleFunctor_map_nullSeqToPi_comp_bijective' hR)

/-- **The derived light solid complexes are the complexes of light solid modules.** For a quotient
`R` of `ℤ`, the essential image of the functor on unbounded derived categories induced by the
inclusion of the light solid `R`-modules into the light condensed `R`-modules consists of the
derived light solid complexes, that is, of those all of whose cohomology modules are light solid. -/
theorem essImage_mapDerivedCategory_lightSolid (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.mapDerivedCategory.essImage = IsDerivedLightSolid := by
  have := projective_lightSolidPi hR
  have := preservesCoproducts_preadditiveCoyoneda_lightSolidPi hR
  have := preservesCoproducts_ι_isLightSolid (R := R)
  have h : homologyIn (IsLightSolid (R := R)).ι.essImage = IsDerivedLightSolid := by
    rw [isDerivedLightSolid_eq_homologyIn, essImage_ι_isLightSolid]
  have : (homologyIn (IsLightSolid (R := R)).ι.essImage).IsTriangulated := h ▸ inferInstance
  rw [← h]
  exact Functor.essImage_mapDerivedCategory_of_projective (isSeparator_lightSolidPi hR)
    (fun M ↦ nullSeqToPi_comp_bijective hR M.property)
    (singleFunctor_map_nullSeqToPi_comp_bijective' hR)
    fun M ↦ M.property.isZero_of_forall_nullSeq_hom_eq_zero

/-- **Derived solidification.** For a quotient `R` of `ℤ`, the functor on unbounded derived
categories induced by the inclusion of the light solid `R`-modules into the light condensed
`R`-modules has a left adjoint. -/
theorem isRightAdjoint_mapDerivedCategory_lightSolid
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.mapDerivedCategory.IsRightAdjoint := by
  have := full_mapDerivedCategory_lightSolid hR
  have := faithful_mapDerivedCategory_lightSolid hR
  have h := essImage_mapDerivedCategory_lightSolid hR
  have hF (K) : IsDerivedLightSolid ((IsLightSolid (R := R)).ι.mapDerivedCategory.obj K) :=
    h ▸ Functor.obj_mem_essImage _ K
  let G := (IsDerivedLightSolid (R := R)).lift _ hF
  have : G.EssSurj := ⟨fun K ↦ by
    obtain ⟨L, ⟨e⟩⟩ : (IsLightSolid (R := R)).ι.mapDerivedCategory.essImage K.obj := by
      rw [h]
      exact K.property
    exact ⟨L, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  have : G.IsEquivalence := { }
  have := isRightAdjoint_ι_isDerivedLightSolid R
  exact Functor.isRightAdjoint_of_iso ((IsDerivedLightSolid (R := R)).liftCompιIso _ hF)

/-- The light solidification of light condensed modules is additive. -/
instance : (IsLightSolid (R := R)).ι.leftAdjoint.Additive :=
  (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).left_adjoint_additive

variable (R) in
/-- **Derived solidification is the left derived functor of solidification.** Every left adjoint of
the functor on unbounded derived categories induced by the inclusion of the light solid modules is
the total left derived functor of the light solidification of light condensed modules. -/
theorem isLeftDerivedFunctor_derivedLightSolidification
    {G : DerivedCategory (LightCondMod.{u} R) ⥤
      DerivedCategory (IsLightSolid (R := R)).FullSubcategory}
    (b : G ⊣ (IsLightSolid (R := R)).ι.mapDerivedCategory) :
    G.IsLeftDerivedFunctor ((Adjunction.ofIsRightAdjoint
      (IsLightSolid (R := R)).ι).mapDerivedCategoryLeftDerivedCounit b)
        (HomotopyCategory.quasiIso (LightCondMod.{u} R) (.up ℤ)) :=
  Adjunction.isLeftDerivedFunctor_of_mapDerivedCategory _ b

end TauCeti
