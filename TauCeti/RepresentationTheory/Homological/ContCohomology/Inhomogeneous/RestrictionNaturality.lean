/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.RestrictionClasses
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Naturality in the coefficients of restriction to a discrete group

On ordinary group cohomology the coefficient morphism is obtained by
restricting the action and forgetting the topology on coefficients.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex

variable {k G H : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]
  (φ : H →ₜ* G) {X Y : TopRep.{0} k G} (f : X ⟶ Y)

/-- Coefficient map for the algebraic representations of the discrete source. -/
abbrev discreteRestrictionMap :
    discreteRestrictionRep φ X ⟶ discreteRestrictionRep φ Y :=
  Rep.ofHom ((resFunctor (φ : H →* G)).map f).hom.toIntertwiningMap

variable (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)

local notation "F" => continuousInhomogeneousCochainsMap X Y (ContinuousMonoidHom.id G) f hX hY
local notation "U" => forget₂ (TopModuleCat k) (ModuleCat k)

theorem restrictDiscreteSource_naturality :
    (F) ≫ restrictDiscreteSource φ Y hY =
      restrictDiscreteSource φ X hX ≫
        groupCohomology.cochainsMap (MonoidHom.id H) (discreteRestrictionMap φ f) := by
  ext i c x
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [restrictDiscreteSource_apply, continuousInhomogeneousCochainsMap_f_apply,
    groupCohomology.cochainsMap_id_f_hom_eq_compLeft]
  exact congrArg f.hom (restrictDiscreteSource_apply φ X hX i c x).symm

include hX hY in
theorem restrictClasses_naturality [LocallyCompactSpace G] (n : ℕ) :
    (U).map (ContinuousCohomology.resMap (ContinuousMonoidHom.id G) f n) ≫
        restrictClasses φ Y n =
      restrictClasses φ X n ≫
        groupCohomology.map (MonoidHom.id H) (discreteRestrictionMap φ f) n := by
  rw [← cancel_epi (continuousInhomogeneousCochainsHomologyIso X hX n).hom,
    ← Category.assoc, ← Category.assoc,
    ← continuousInhomogeneousCochainsHomologyIso_hom_naturality
      (ContinuousMonoidHom.id G) f hX hY n,
    Category.assoc, restrictClasses_eq, restrictClasses_eq]
  exact (homologyMap_comp _ _ _).symm.trans
    ((congrArg (homologyMap · n) (restrictDiscreteSource_naturality φ f hX hY)).trans
      (homologyMap_comp _ _ _))

end TopRep
