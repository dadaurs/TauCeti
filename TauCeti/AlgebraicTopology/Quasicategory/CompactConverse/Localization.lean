/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Image
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Presentable

/-!
# Compact objects under reflective localization

A reflector out of a κ-accessible quasicategory preserves κ-compact objects
exactly when the local objects are closed under κ-filtered colimits. In
that case, it suffices to take filtered colimits of the reflections of a
generating family to recover all local objects.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W) (κ : Cardinal.{w})
    [SSet.IsCardinalAccessible C.obj κ]

include adj h

/-- A reflector preserves κ-compact objects if and only if the local objects
are closed under κ-filtered colimits computed in the ambient category. -/
theorem preservesCompactObjects_iff_isClosedUnderCardinalFilteredColimits :
    QCat.PreservesCompactObjects F κ ↔
      IsClosedUnderCardinalFilteredColimits (IsLocalObject W) κ := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := adj.hasCardinalFilteredColimits_of_isFullyFaithful_right κ
  rw [← adj.rightAdjoint_preservesCardinalFilteredColimits_iff κ]
  constructor
  · intro _
    have he : IsLocalObject W = fun x ↦
        (SSet.mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk x) :=
      funext fun x ↦ propext ((h.isLocalObject_iff x).trans (adj.isLocalObject_iff_mem_essImage x))
    rw [he]
    exact adj.isClosedUnderCardinalFilteredColimits_essImage_right κ
  · intro hc
    exact (adj.preservesCardinalFilteredColimits_localObjects_iff h κ).1
      hc.preservesCardinalFilteredColimits

/-- A reflector preserves κ-compact objects exactly when the local objects
are a fixed point of the relative Ind construction. -/
theorem preservesCompactObjects_iff_indHull_eq_localObjects :
    QCat.PreservesCompactObjects F κ ↔ indHull {x | IsLocalObject W x} κ = localObjects W := by
  rw [adj.preservesCompactObjects_iff_isClosedUnderCardinalFilteredColimits h κ,
    localObjects, indHull_eq_fullSubcategory_iff]
  have := adj.isFullyFaithful_right_of_isLocalization h
  refine ⟨fun hc ↦ ⟨?_, hc⟩, And.right⟩
  apply isClosedUnderEquivalences_iff.mpr
  intro x y e he hx
  have := he.isIso_homotopyCategoryHomMk
  rw [h.isLocalObject_iff, adj.isLocalObject_iff_mem_essImage] at hx ⊢
  exact Functor.essImage.ofIso (asIso (HomotopyCategory.homMk e)) hx

/-- The local objects are precisely the κ-filtered colimits of the
reflections of the original generators if the reflector preserves compacts. -/
theorem indHull_reflections_eq_localObjects {S : Set (C.obj _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (hF : QCat.PreservesCompactObjects F κ) :
    indHull ((fun x ↦ G.hom.app _ (F.hom.app _ x)) '' S) κ = localObjects W := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  have := adj.essSurj_of_isFullyFaithful_right
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := adj.hasCardinalFilteredColimits_of_isFullyFaithful_right κ
  have := (adj.rightAdjoint_preservesCardinalFilteredColimits_iff κ).2 hF
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  simpa only [Set.image_image] using adj.indHull_eq_localObjects h (hS.image F.hom)

end CategoryTheory.Bicategory.Adjunction
