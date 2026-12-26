/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.CompactPresentation
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.IdempotentCompletion

/-!
# Compact objects after localization

A κ-compact generating family remains a κ-compact generating family after
reflective localization at arrows with κ-compact endpoints. The full
subquasicategory of compact objects is therefore exactly the retract closure
of the images of the original generators.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)
    {κ : Cardinal.{w}} (hw : HasCompactEndpoints W κ)
    {S : Set (C.obj _⦋0⦌)} (hs : GeneratesUnderCardinalFilteredColimits S κ)
    (hc : ∀ s ∈ S, IsCardinalCompact s κ)

include adj h hw hs hc

/-- The images of any given compact generating family are compact generators. -/
theorem localizedGenerators :
    GeneratesUnderCardinalFilteredColimits ((fun x ↦ F.hom.app _ x) '' S) κ ∧
      ∀ d ∈ (fun x ↦ F.hom.app _ x) '' S, IsCardinalCompact d κ := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  have := adj.essSurj_of_isFullyFaithful_right
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  refine ⟨hs.image F.hom, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hc x hx
  exact adj.isCardinalCompact_obj_of_compactEndpoints h hw x

/-- Compact objects of the localization are retracts of images of generators. -/
theorem isCardinalCompact_iff_retract_localizedGenerator (d : D.obj _⦋0⦌) :
    IsCardinalCompact d κ ↔ ∃ x ∈ S,
      Nonempty (Retract (HomotopyCategory.mk d) (HomotopyCategory.mk (F.hom.app _ x))) := by
  obtain ⟨hg, hk⟩ := adj.localizedGenerators h hw hs hc
  rw [hg.isCardinalCompact_iff hk]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hr⟩
    exact ⟨x, hx, hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hr⟩

/-- The comparison as an equality of full subquasicategories, including
all higher simplices. -/
theorem compactObjects_eq_retractClosure_localizedGenerators :
    D.obj.compactObjects κ = D.obj.fullEnhancedSubcategory
      (retractClosure (· ∈ (fun x ↦ F.hom.app _ x) '' S)) := by
  obtain ⟨hg, hk⟩ := adj.localizedGenerators h hw hs hc
  exact hg.compactObjects_eq_retractClosure hk

end CategoryTheory.Bicategory.Adjunction
