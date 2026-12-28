/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapImage
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapNested
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Composition

/-!
# Mapping spaces for nested geometric setups

The full subspace of correspondences whose right leg lies in a smaller
geometric setup is the mapping space of that setup. The composition
calculation uses the pullback square of a triangle of correspondences.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}} {E F : Set (C _⦋1⦌)}

/-- The right-leg condition is closed under composition of spans. -/
lemma sndLeg_mem_of_comp (hF : IsGeometricSetup C F) (t : (corr C E) _⦋2⦌)
    (ha : sndLeg ((corr C E).δ 2 t) ∈ F) (hb : sndLeg ((corr C E).δ 0 t) ∈ F) :
    sndLeg ((corr C E).δ 1 t) ∈ F := by
  obtain ⟨r, hr₂, hr₀, hr₁⟩ := sndLeg_comp t
  rw [← hr₁]
  apply hF.mem_of_δ_two_of_δ_zero
  · rw [hr₂]
    apply hF.mem_of_isPullbackSquare (isPullbackSquare t)
    rwa [edgeFst_one]
  · rwa [hr₀]

variable [Quasicategory C] (hF : IsGeometricSetup C F) (h : F ⊆ E)
  (x y : (corr C F) _⦋0⦌)

include hF in
lemma range_map_of_subset_one :
    (Subcomplex.range (map (.of_subset h))).obj (op ⦋1⦌) = sndLeg ⁻¹' F := by
  rw [range_map_of_subset hF h]
  ext s
  rw [mem_rightLegSubcategory_iff hF]
  exact isSimplex_one_iff hF _

/-- Correspondences whose right leg lies in the smaller setup, with
all higher homotopies between them. -/
noncomputable def rightLegSpace (F : Set (C _⦋1⦌)) (x y : (corr C E) _⦋0⦌) :
    ((corr C E).mappingSpace x y : SSet).Subcomplex :=
  mappingSpace.onEdges x y (sndLeg ⁻¹' F)

include hF in
theorem range_mappingSpace_map_of_subset :
    Subcomplex.range (mappingSpace.map x y (map (.of_subset h))) =
      rightLegSpace F ((map (.of_subset h)).app _ x) ((map (.of_subset h)).app _ y) := by
  rw [mappingSpace.range_map_of_wide]
  · rw [range_map_of_subset_one hF h]
    rfl
  · rw [range_map_of_subset_one hF h, range_map_of_subset hF h]
    exact le_rfl
  · rw [range_map_of_subset_one hF h]
    exact sndLeg_mem_of_comp hF

/-- The induced map on mapping spaces identifies the smaller mapping
space with the full subspace of correspondences having right leg in F. -/
noncomputable def rightLegSpaceIso :
    ((corr C F).mappingSpace x y : SSet) ≅
      (rightLegSpace F ((map (.of_subset h)).app _ x) ((map (.of_subset h)).app _ y) : SSet) :=
  Subcomplex.isoOfRangeEq (mappingSpace.map x y (map (.of_subset h)))
    (rightLegSpace F _ _).ι (by
      exact (range_mappingSpace_map_of_subset hF h x y).trans (Subfunctor.range_ι _).symm)

@[reassoc (attr := simp)]
lemma rightLegSpaceIso_hom_comp :
    (rightLegSpaceIso hF h x y).hom ≫ (rightLegSpace F _ _).ι =
      mappingSpace.map x y (map (.of_subset h)) := by
  rw [rightLegSpaceIso, Subcomplex.isoOfRangeEq_hom_comp]

end SSet.corr
