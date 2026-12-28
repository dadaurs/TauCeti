/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanCovariantLift
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Full faithfulness of the covariant functor to its wide subcategory

The two-sided mapping spaces of a left-leg subcategory identify strictly
with the full spaces of spans satisfying the left-leg condition. For the
minimal class, this makes the covariant functor fully faithful.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}} {E F : Set (C _⦋1⦌)}
  (hF : IsGeometricSetup C F) (x y : (leftLegSubcategory C E F : SSet) _⦋0⦌)

include hF in
lemma range_mappingSpace_map_leftLegSubcategory_ι :
    Subcomplex.range (mappingSpace.map x y (leftLegSubcategory C E F).ι) =
      leftLegSpace F ((leftLegSubcategory C E F).ι.app _ x)
        ((leftLegSubcategory C E F).ι.app _ y) := by
  have hA : Subcomplex.range (leftLegSubcategory C E F).ι = leftLegSubcategory C E F :=
    Subfunctor.range_ι _
  rw [mappingSpace.range_map_of_wide]
  · rw [hA, leftLegSubcategory_obj_one hF]
    rfl
  · rw [hA, leftLegSubcategory_obj_one hF]
    exact le_rfl
  · rw [hA, leftLegSubcategory_obj_one hF]
    exact fstLeg_mem_of_comp hF

/-- Mapping spaces of the wide subcategory are precisely the full spaces
cut out by admissibility of the left leg. -/
noncomputable def leftLegSpaceIso :
    ((leftLegSubcategory C E F : SSet).mappingSpace x y : SSet) ≅
      (leftLegSpace F ((leftLegSubcategory C E F).ι.app _ x)
        ((leftLegSubcategory C E F).ι.app _ y) : SSet) :=
  Subcomplex.isoOfRangeEq (mappingSpace.map x y (leftLegSubcategory C E F).ι)
    (leftLegSpace F ((leftLegSubcategory C E F).ι.app _ x)
        ((leftLegSubcategory C E F).ι.app _ y)).ι
    ((range_mappingSpace_map_leftLegSubcategory_ι hF x y).trans (Subfunctor.range_ι _).symm)

@[reassoc]
lemma leftLegSpaceIso_hom_comp :
    (leftLegSpaceIso hF x y).hom ≫ (leftLegSpace F ((leftLegSubcategory C E F).ι.app _ x)
        ((leftLegSubcategory C E F).ι.app _ y)).ι =
      mappingSpace.map x y (leftLegSubcategory C E F).ι := by
  rw [leftLegSpaceIso, Subcomplex.isoOfRangeEq_hom_comp]

variable [Quasicategory C] (hE : IsGeometricSetup C E)
  (a b : (wideSubcategory C E : SSet) _⦋0⦌)

include hE in
lemma mappingSpace_map_covariantLift_comp :
    mappingSpace.map a b (covariantLift E) ≫
      (leftLegSpaceIso isGeometricSetup_core ((covariantLift E).app _ a)
        ((covariantLift E).app _ b)).hom = covariantMappingSpace hE a b := by
  apply (cancel_mono (leftLegSpace (C.core.obj (op ⦋1⦌)) ((covariant E).app _ a)
    ((covariant E).app _ b)).ι).mp
  erw [covariantMappingSpace_comp, Category.assoc, leftLegSpaceIso_hom_comp,
    ← mappingSpace.map_comp]
  rfl

include hE in
theorem isWeakHomotopyEquivalence_mappingSpace_map_covariantLift :
    IsWeakHomotopyEquivalence (mappingSpace.map a b (covariantLift E)) := by
  let e := leftLegSpaceIso isGeometricSetup_core ((covariantLift E).app _ a)
    ((covariantLift E).app _ b)
  have : IsWeakHomotopyEquivalence (mappingSpace.map a b (covariantLift E) ≫ e.hom) := by
    rw [show e = _ from rfl, mappingSpace_map_covariantLift_comp hE]
    exact isWeakHomotopyEquivalence_covariantMappingSpace hE a b
  exact IsWeakHomotopyEquivalence.of_postcomp (mappingSpace.map a b (covariantLift E)) e.hom

include hE in
/-- The canonical functor from admissible arrows to correspondences with
invertible left leg is fully faithful. -/
theorem isFullyFaithful_covariantLift : IsFullyFaithful (covariantLift E) := by
  have := hE.quasicategory_wideSubcategory
  have := quasicategory_leftLegSubcategory hE isGeometricSetup_core
  rw [isFullyFaithful_iff_weakEquivalence_mappingSpace_map]
  intro x y
  have := isWeakHomotopyEquivalence_mappingSpace_map_covariantLift hE x y
  exact modelCategoryQuillen.weakEquivalence_of_isWeakHomotopyEquivalence _

end SSet.corr
