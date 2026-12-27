/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Dense
public import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

/-!
# Detecting restriction comparisons on the underlying abelian groups

Changing scalars to the integers preserves and reflects the comparison
on continuous cohomology. This lets an additive dimension-shifting
calculation produce a quasi-isomorphism of complexes of linear cochains.
-/

public section

namespace TopRep

open CategoryTheory HomologicalComplex ContinuousCohomology TauCeti.ContCohomology

variable {R G H : Type} [Ring R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : H →ₜ* G) (X : TopRep.{0} R G)

local notation "Y" => res (φ : H →* G) X
local notation "U" => forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem isIso_resRestrict_id :
    IsIso (resRestrictScalarsIntMap (φ : H →* G) (𝟙 (Y))) := by
  let g : restrictScalarsInt.obj (Y) ⟶ res (φ : H →* G) (restrictScalarsInt.obj X) :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℤ X.V
        isIntertwining' h := by
          apply ContinuousLinearMap.ext
          intro x
          change (restrictScalarsInt.obj (Y)).ρ h x = (restrictScalarsInt.obj X).ρ (φ h) x
          rw [restrictScalarsInt_obj_ρ_apply, restrictScalarsInt_obj_ρ_apply]
          rfl }
  refine ⟨g, ?_, ?_⟩ <;> ext x <;>
    exact resRestrictScalarsIntMap_hom_apply (φ : H →* G) (𝟙 (Y)) x

theorem quasiIsoAt_restrictHomogeneous_scalars_iff (n : ℕ) :
    QuasiIsoAt (restrictHomogeneous φ (restrictScalarsInt.obj X)) n ↔
      QuasiIsoAt (restrictHomogeneous φ X) n := by
  have := isIso_resRestrict_id φ X
  rw [quasiIsoAt_restrictHomogeneous_iff, quasiIsoAt_restrictHomogeneous_iff]
  have he := map_comp_restrictScalarsIntIso_hom_of_hom φ (𝟙 (Y)) n
  have h := congrArg (U).map he
  rw [ContinuousCohomology.resMap_eq_comp, resNatTrans_app_eq_resMap, Functor.map_comp,
    Functor.map_comp, Functor.map_comp] at h
  have hh := iff_of_eq (congrArg IsIso h)
  rw [isIso_comp_right_iff, isIso_comp_right_iff, isIso_comp_left_iff] at hh
  refine hh.trans ?_
  rw [ConcreteCategory.isIso_iff_bijective, ConcreteCategory.isIso_iff_bijective]
  rfl

theorem quasiIso_restrictHomogeneous_scalars_iff :
    QuasiIso (restrictHomogeneous φ (restrictScalarsInt.obj X)) ↔
      QuasiIso (restrictHomogeneous φ X) := by
  simp only [quasiIso_iff, quasiIsoAt_restrictHomogeneous_scalars_iff]

end TopRep
