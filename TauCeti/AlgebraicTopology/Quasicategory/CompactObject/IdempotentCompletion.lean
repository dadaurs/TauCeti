/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Comparison
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable

/-!
# Identifying the compact objects of a filtered completion

Suppose a full subcategory of compact objects generates the ambient
quasicategory under small cardinal-filtered colimits. Its retract closure
is the full subcategory of compact objects. If the generating subcategory
is already idempotent complete, its inclusion into the compact objects is
a categorical equivalence.

The result is intrinsic to the presentation. It requires neither a chosen
presheaf model for the completion nor a smallness assumption on its generators.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {κ : Cardinal.{w}} {S : Set (C _⦋0⦌)}

/-- Compact objects in an idempotent complete ambient category are idempotent complete. -/
instance isIdempotentComplete_compactObjects (C : SSet.{u}) [C.Quasicategory]
    [C.IsIdempotentComplete] (κ : Cardinal.{w}) :
    (C.compactObjects κ : SSet).IsIdempotentComplete := by
  rw [compactObjects_eq]
  exact isIdempotentComplete_fullEnhancedSubcategory fun h r ↦ IsCardinalCompact.of_retract r

namespace GeneratesUnderCardinalFilteredColimits

/-- The compact objects are exactly the retract closure of any compact generating family. -/
theorem compactObjects_eq_retractClosure
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (hc : ∀ y ∈ S, IsCardinalCompact y κ) :
    C.compactObjects κ = C.fullEnhancedSubcategory (retractClosure (· ∈ S)) := by
  rw [compactObjects_eq]
  exact congrArg C.fullEnhancedSubcategory
    (funext fun x ↦ propext ((hS.isCardinalCompact_iff hc x).trans
      (retractClosure_iff _ _).symm))

/-- For idempotent complete generators the compact objects are precisely their
essential image in the ambient category. -/
theorem isCardinalCompact_iff_exists_iso
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (hc : ∀ y ∈ S, IsCardinalCompact y κ)
    [IsIdempotentComplete (C.fullEnhancedSubcategory (· ∈ S) : SSet)] (x : C _⦋0⦌) :
    IsCardinalCompact x κ ↔
      ∃ y ∈ S, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :=
  (hS.isCardinalCompact_iff hc x).trans ((retractClosure_iff (· ∈ S) x).symm.trans
    (retractClosure_iff_exists_iso x))

/-- The comparison with the compact objects is a categorical equivalence
whose forward map is the given inclusion over the ambient quasicategory. -/
theorem exists_equivalence_compactObjects
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (hc : ∀ y ∈ S, IsCardinalCompact y κ)
    [IsIdempotentComplete (C.fullEnhancedSubcategory (· ∈ S) : SSet)] :
    ∃ e : Bicategory.Equivalence
        (⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩ : QCat)
        (⟨C.compactObjects κ, inferInstance⟩ : QCat),
      e.hom.hom ≫ (C.compactObjects κ).ι = (C.fullEnhancedSubcategory (· ∈ S)).ι := by
  suffices ∀ (K : C.Subcomplex), K = C.fullEnhancedSubcategory (retractClosure (· ∈ S)) →
      ∀ h : (K : SSet).Quasicategory, ∃ e : Bicategory.Equivalence
        (⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩ : QCat) (⟨K, h⟩ : QCat),
        e.hom.hom ≫ K.ι = (C.fullEnhancedSubcategory (· ∈ S)).ι from
    this _ (hS.compactObjects_eq_retractClosure hc) inferInstance
  rintro K rfl h
  obtain ⟨e, he⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1
    (QCat.isCategoricalEquivalence_retractClosure (· ∈ S))
  refine ⟨e, ?_⟩
  rw [he]
  exact (fullEnhancedSubcategory.map_ι (P := (· ∈ S)) (Q := retractClosure (· ∈ S))
    (𝟙 C) (le_retractClosure _)).trans (Category.comp_id _)

end GeneratesUnderCardinalFilteredColimits

end SSet
