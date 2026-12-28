/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Closure
public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Generators
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Presentable
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Filtered colimits in essential images of adjoints

The locus of invertibility of a transformation between functors preserving
κ-filtered colimits is closed under such colimits. Applied to the unit and
counit, this gives closure for either fully faithful adjoint.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace SSet

variable {C D : SSet.{u}} [D.Quasicategory] {f g : C ⟶ D}

/-- The equivalence locus of a natural transformation between functors
preserving κ-filtered colimits is closed under κ-filtered colimits. -/
theorem Homotopy.isClosedUnderCardinalFilteredColimits (H : Homotopy f g) (κ : Cardinal.{w})
    [PreservesCardinalFilteredColimits f κ] [PreservesCardinalFilteredColimits g κ] :
    IsClosedUnderCardinalFilteredColimits (fun x ↦ (H.component x).IsEquivalence) κ := by
  intro K _ _ p hp c hc
  exact H.isEquivalence_component_of_isColimit_map c hp
    (PreservesCardinalFilteredColimits.isColimit_map κ (Category.id_comp _) hc)
    (PreservesCardinalFilteredColimits.isColimit_map κ (Category.id_comp _) hc)

end SSet

namespace CategoryTheory.Bicategory.Adjunction


variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    (κ : Cardinal.{w}) [SSet.PreservesCardinalFilteredColimits G.hom κ]

include adj

/-- Closure in the ambient category of the essential image of a fully
faithful right adjoint preserving filtered colimits. -/
theorem isClosedUnderCardinalFilteredColimits_essImage_right [SSet.IsFullyFaithful G.hom] :
    IsClosedUnderCardinalFilteredColimits
      (fun x ↦ (SSet.mapHomotopyCategory G.hom).essImage (SSet.HomotopyCategory.mk x)) κ := by
  obtain ⟨H, hH⟩ := adj.exists_homotopy_unit
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  suffices (fun x ↦ (SSet.mapHomotopyCategory G.hom).essImage (SSet.HomotopyCategory.mk x)) =
      (fun x ↦ (H.component x).IsEquivalence) by
    rw [this]
    exact H.isClosedUnderCardinalFilteredColimits κ
  funext x
  obtain ⟨e, he, h⟩ := hH x
  apply propext
  erw [← adj.mapHomotopyCategory.isIso_unit_app_iff_mem_essImage, h,
    ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e]
  exact Edge.isEquivalence_iff_of_edge_eq (he.trans (H.component_edge x).symm)

/-- Closure in the ambient category of the essential image of a fully
faithful left adjoint, provided the right adjoint preserves filtered colimits. -/
theorem isClosedUnderCardinalFilteredColimits_essImage_left [SSet.IsFullyFaithful F.hom] :
    IsClosedUnderCardinalFilteredColimits
      (fun x ↦ (SSet.mapHomotopyCategory F.hom).essImage (SSet.HomotopyCategory.mk x)) κ := by
  obtain ⟨H, hH⟩ := adj.exists_homotopy_counit
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  suffices (fun x ↦ (SSet.mapHomotopyCategory F.hom).essImage (SSet.HomotopyCategory.mk x)) =
      (fun x ↦ (H.component x).IsEquivalence) by
    rw [this]
    exact H.isClosedUnderCardinalFilteredColimits κ
  funext x
  obtain ⟨e, he, h⟩ := hH x
  apply propext
  erw [← adj.mapHomotopyCategory.isIso_counit_app_iff_mem_essImage, h,
    ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e]
  exact Edge.isEquivalence_iff_of_edge_eq (he.trans (H.component_edge x).symm)

end CategoryTheory.Bicategory.Adjunction
