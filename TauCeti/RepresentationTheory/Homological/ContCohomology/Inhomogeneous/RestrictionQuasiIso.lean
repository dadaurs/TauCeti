/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Map
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DiscreteSource

/-!
# Transport of restriction comparisons to inhomogeneous cochains

Restriction along a homomorphism from a discrete group can be computed
by the continuous inhomogeneous restriction followed by the discrete
source isomorphism. The resulting map is evaluation on the image tuples.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex ContinuousCohomology

variable {k G H : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : H →ₜ* G) (X : TopRep.{0} k G)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)

local notation "Y" => res (φ : H →* G) X

theorem quasiIso_inhomogeneous_restriction_iff [LocallyCompactSpace G] [LocallyCompactSpace H]
    (hY : Continuous fun q : H × (Y).V ↦ (Y).ρ q.1 q.2) :
    QuasiIso (continuousInhomogeneousCochainsMap X (Y) φ (𝟙 _) hX hY) ↔
      QuasiIso (restrictHomogeneous φ X) := by
  have e : cochainsResMap φ (𝟙 (Y)) = (homogeneousCochainsResNatTrans k φ).app X := by
    simp [cochainsResMap]
  rw [← quasiIso_iff_comp_right _ (continuousInhomogeneousCochainsIso (Y) hY).hom,
    continuousInhomogeneousCochainsIso_hom_naturality, quasiIso_iff_comp_left, e]

variable [DiscreteTopology H]

/-- Forget the topology on the restricted coefficient module. -/
abbrev discreteRestrictionRep : Rep k H := Rep.of (Y).ρ.toRepresentation

/-- Homomorphism from continuous cochains to ordinary cochains on a discrete source. -/
def restrictDiscreteSource :
    continuousInhomogeneousCochains X hX ⟶
      groupCohomology.inhomogeneousCochains (discreteRestrictionRep φ X) :=
  let hY : Continuous fun q : H × (Y).V ↦ (Y).ρ q.1 q.2 :=
    hX.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)
  continuousInhomogeneousCochainsMap X (Y) φ (𝟙 _) hX hY ≫
    (discreteSourceIso (Y) (discreteRestrictionRep φ X) (LinearEquiv.refl _ _)
      (fun _ _ ↦ rfl) hY).inv

theorem restrictDiscreteSource_apply (n : ℕ) (c : C(Fin n → G, X.V)) (x : Fin n → H) :
    ((restrictDiscreteSource φ X hX).f n).hom c x = c (φ ∘ x) := by
  simp only [restrictDiscreteSource, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  erw [discreteSourceIso_inv_apply,
    continuousInhomogeneousCochainsMap_f_apply]
  rfl

theorem quasiIso_restrictDiscreteSource_iff [LocallyCompactSpace G] :
    QuasiIso (restrictDiscreteSource φ X hX) ↔ QuasiIso (restrictHomogeneous φ X) := by
  unfold restrictDiscreteSource
  dsimp only
  rw [quasiIso_iff_comp_right, quasiIso_inhomogeneous_restriction_iff]

end TopRep
