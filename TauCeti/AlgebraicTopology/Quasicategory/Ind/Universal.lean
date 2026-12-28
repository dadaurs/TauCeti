/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Model
public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Recovery
public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Closure

/-!
# Universal property of a relative Ind completion

If a small idempotent complete family of compact objects has relative Ind
hull closed under filtered colimits, the actual inclusion of this family
induces an equivalence by restriction.
-/

public section

open CategoryTheory Simplicial MonoidalClosed

universe w u

namespace SSet.indHull

variable {C : SSet.{u}} [C.Quasicategory] {S : Set (C _⦋0⦌)} {κ : Cardinal.{w}}
  [IsLocallySmall.{w} C] [Small.{w} S]
  [IsIdempotentComplete (C.fullEnhancedSubcategory (· ∈ S) : SSet)]
  (hc : ∀ y ∈ S, IsCardinalCompact y κ) (hκ : κ.IsRegular)

include hc hκ

/-- A relative Ind model with the specified inclusion as its generating functor. -/
theorem exists_model [HasCardinalFilteredColimits (indHull S κ : SSet) κ]
    [PreservesCardinalFilteredColimits (indHull S κ).ι κ] :
    ∃ e : Bicategory.Equivalence
        (⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩ : QCat)
        (QCat.compactPart ⟨indHull S κ, inferInstance⟩ κ),
      (IndModel.mk ⟨indHull S κ, inferInstance⟩ (isCardinalAccessible hc hκ) e).inclusion.hom =
        inclusion S κ := by
  obtain ⟨e, he⟩ := exists_equivalence_compactObjects hc
  exact ⟨e, he⟩

/-- Restriction to the original generators is an equivalence of functor quasicategories. -/
theorem isCategoricalEquivalence_restrict [HasCardinalFilteredColimits C κ]
    (h : IsClosedUnderCardinalFilteredColimits (IsIndObject S κ) κ)
    (D : SSet.{u}) [D.Quasicategory] [HasCardinalFilteredColimits D κ] :
    QCat.IsCategoricalEquivalence
      (X := ⟨cardinalFilteredColimitFunctors (indHull S κ : SSet) D κ, inferInstance⟩)
      (Y := ⟨(ihom (C.fullEnhancedSubcategory (· ∈ S) : SSet)).obj D, inferInstance⟩)
      (ObjectProperty.homMk ((cardinalFilteredColimitFunctors (indHull S κ : SSet) D κ).ι ≫
        (pre (inclusion S κ)).app D)) := by
  have : HasCardinalFilteredColimits (indHull S κ : SSet) κ := h.hasCardinalFilteredColimits
  have : PreservesCardinalFilteredColimits (indHull S κ).ι κ := h.preservesCardinalFilteredColimits
  obtain ⟨e, he⟩ := exists_model hc hκ
  rw [← he]
  let I : IndModel κ (⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩ : QCat) :=
    ⟨⟨indHull S κ, inferInstance⟩, isCardinalAccessible hc hκ, e⟩
  exact I.isCategoricalEquivalence_restrict D

end SSet.indHull
