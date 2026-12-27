/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.RestrictionQuasiIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Dense

/-!
# Restriction to ordinary group cohomology

For a discrete source, evaluation of inhomogeneous cochains induces the
same map on cohomology as Mathlib's homogeneous restriction followed by
the discrete group comparison.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex

variable {k G H : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]
  (φ : H →ₜ* G) (X : TopRep.{0} k G)

local notation "Y" => res (φ : H →* G) X
local notation "U" => forget₂ (TopModuleCat k) (ModuleCat k)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem continuous_discrete_action (A : TopRep.{0} k H) :
    Continuous fun q : H × A.V ↦ A.ρ q.1 q.2 := by
  rw [continuous_prod_of_discrete_left]
  exact fun g ↦ (A.ρ g).continuous

/-- Ordinary cohomology with the restricted action is continuous cohomology
of the discrete source with its restricted topological coefficients. -/
def restrictedSourceIso (n : ℕ) :
    groupCohomology (discreteRestrictionRep φ X) n ≅
      (U).obj (continuousCohomology n (Y)) :=
  discreteSourceCohomologyIso (Y) (discreteRestrictionRep φ X) (LinearEquiv.refl _ _)
    (fun _ _ ↦ rfl) (continuous_discrete_action _) n

/-- Pullback from continuous to ordinary group cohomology. -/
def restrictClasses (n : ℕ) :
    (U).obj (continuousCohomology n X) ⟶ groupCohomology (discreteRestrictionRep φ X) n :=
  (U).map (ContinuousCohomology.resMap φ (𝟙 (Y)) n) ≫ (restrictedSourceIso φ X n).inv

theorem restrictClasses_apply (n : ℕ) (a : continuousCohomology n X) :
    restrictClasses φ X n a = (restrictedSourceIso φ X n).inv
      (ContinuousCohomology.resMap φ (𝟙 (Y)) n a) := by
  rfl

variable [LocallyCompactSpace G]

private theorem map_comp_discreteSource
    (B : TopRep.{0} k H) (A : Rep k H) (e : A.V ≃ₗ[k] B.V)
    (he : ∀ g m, e (A.ρ g m) = B.ρ g (e m))
    (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
    (hB : Continuous fun q : H × B.V ↦ B.ρ q.1 q.2)
    (f : (Y) ⟶ B) (n : ℕ) :
    (continuousInhomogeneousCochainsHomologyIso X hX n).hom ≫
        (U).map (ContinuousCohomology.resMap φ f n) ≫
        (discreteSourceCohomologyIso B A e he hB n).inv =
      homologyMap (continuousInhomogeneousCochainsMap X B φ f hX hB ≫
        (discreteSourceIso B A e he hB).inv) n := by
  rw [discreteSourceCohomologyIso_inv, ← Category.assoc,
    ← continuousInhomogeneousCochainsHomologyIso_hom_naturality φ f hX hB n,
    Category.assoc, Iso.hom_inv_id_assoc, homologyMap_comp]

theorem restrictClasses_eq (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (n : ℕ) :
    (continuousInhomogeneousCochainsHomologyIso X hX n).hom ≫ restrictClasses φ X n =
      homologyMap (restrictDiscreteSource φ X hX) n := by
  let hY := continuous_discrete_action (Y)
  let e := discreteSourceIso (Y) (discreteRestrictionRep φ X) (LinearEquiv.refl _ _)
    (fun _ _ ↦ rfl) hY
  have he : restrictDiscreteSource φ X hX =
      continuousInhomogeneousCochainsMap X (Y) φ (𝟙 _) hX hY ≫ e.inv := by
    ext n c x
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [restrictDiscreteSource_apply, discreteSourceIso_inv_apply,
      continuousInhomogeneousCochainsMap_f_apply]
    rfl
  rw [he]
  exact map_comp_discreteSource φ X (Y) (discreteRestrictionRep φ X)
    (LinearEquiv.refl _ _) (fun _ _ ↦ rfl) hX hY (𝟙 _) n

theorem isIso_restrictClasses_iff (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (n : ℕ) :
    IsIso (restrictClasses φ X n) ↔ QuasiIsoAt (restrictDiscreteSource φ X hX) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ← restrictClasses_eq, isIso_comp_left_iff]

instance (n : ℕ) [QuasiIso (restrictHomogeneous φ X)] :
    IsIso (restrictClasses φ X n) := by
  unfold restrictClasses
  have := (quasiIsoAt_restrictHomogeneous_iff φ X n).mp inferInstance
  infer_instance

end TopRep
