/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import TauCeti.RingTheory.CotangentComplex.BaseChange
public import TauCeti.RingTheory.CotangentComplex.HomologyNegOne
public import TauCeti.RingTheory.CotangentComplex.TransitivityMaps

/-!
# Low-degree localization of the cotangent complex

For a formally étale upper map the first transitivity morphism induces an isomorphism
in degree zero, and the relative cotangent complex has cohomology only in degrees at
most `-2`. Both conclusions apply to arbitrary localizations.
-/

public section

noncomputable section

open CategoryTheory TauCeti HomologicalComplex
open scoped ChangeOfRings

universe w w' u

namespace Algebra.CotangentComplex

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra B C]

section Relative

variable [HasDerivedCategory.{w'} (ModuleCat.{u} C)]

/-- The relative cotangent complex of a formally étale map vanishes in degrees
`-1` and above. -/
theorem isLE_neg_two_of_formallyEtale [FormallyEtale B C] :
    (CotangentComplex B C).IsLE (-2) := by
  refine (DerivedCategory.isLE_iff _ _).mpr fun n hn ↦ ?_
  by_cases h : n = -1
  · subst n
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of C (H1Cotangent B C))).of_iso
      (homologyNegOneIso B C)
  · exact (DerivedCategory.isLE_iff _ _).mp (isLE_neg_one B C) n (by omega)

/-- In particular the relative cotangent complex of a localization has no cohomology
in degrees `-1` and above. -/
theorem isLE_neg_two_of_isLocalization (S : Submonoid B) [IsLocalization S C] :
    (CotangentComplex B C).IsLE (-2) := by
  have : FormallyEtale B C := FormallyEtale.of_isLocalization S
  exact isLE_neg_two_of_formallyEtale B C

end Relative

variable [Algebra A B] [Algebra A C] [IsScalarTower A B C]

/-- In degree zero the first comparison on polynomial resolutions is invertible
when the upper map is formally étale. -/
theorem quasiIsoAt_modelFirstMap_zero_of_formallyEtale [FormallyEtale B C] :
    QuasiIsoAt (modelFirstMap A B C) 0 := by
  let e : (ModuleCat.extendScalars (algebraMap B C)).obj (ModuleCat.of B Ω[B⁄A]) ≅
      ModuleCat.of C Ω[C⁄A] :=
    ModuleCat.extendScalarsAlgebraMapIso _ ≪≫
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B C).toModuleIso
  have he (x : B) : e.hom.hom ((1 : C) ⊗ₜ[B, algebraMap B C] KaehlerDifferential.D A B x) =
      KaehlerDifferential.D A C (algebraMap B C x) := by
    unfold e
    erw [Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B C).eq_symm_apply.mp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap A B C x).symm
  rw [modelFirstMap, ← quasiIsoAt_iff_comp_right _ (modelToKaehler A C) 0,
    modelBaseChangeMap_comp_modelToKaehler _ _ _ e.hom he]
  infer_instance

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} C)]

/-- The canonical derived comparison is invertible on degree-zero cohomology for a
formally étale upper map. -/
theorem isIso_homologyZero_firstMap_of_formallyEtale [FormallyEtale B C] :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).map (firstMap A B C)) := by
  rw [firstMap_eq]
  unfold CotangentComplex
  rw [Functor.map_comp, isIso_comp_left_iff]
  exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) 0)
    (modelFirstMap A B C)).2 ((quasiIsoAt_iff_isIso_homologyMap _ _).mp
      (quasiIsoAt_modelFirstMap_zero_of_formallyEtale A B C))

/-- The canonical map from the derived localization of the cotangent complex to the
cotangent complex of the localization induces an isomorphism in degree zero. -/
theorem isIso_homologyZero_firstMap_of_isLocalization (S : Submonoid B) [IsLocalization S C] :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).map (firstMap A B C)) := by
  have : FormallyEtale B C := FormallyEtale.of_isLocalization S
  exact isIso_homologyZero_firstMap_of_formallyEtale A B C

end Algebra.CotangentComplex
