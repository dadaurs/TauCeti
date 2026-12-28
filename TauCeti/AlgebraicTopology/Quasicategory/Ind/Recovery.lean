/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Compact

/-!
# Recovering idempotent complete generators from the Ind category

The canonical comparison from an idempotent complete full subcategory of
compact generators to the compact objects of its relative Ind category
is a categorical equivalence over the ambient category.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

namespace fullEnhancedSubcategory

variable {C : SSet.{u}} {P Q : C _⦋0⦌ → Prop} (h : P ≤ Q)

/-- Taking a full subcategory inside a larger full subcategory gives the
original full subcategory, canonically over the ambient simplicial set. -/
noncomputable def nestedIso :
    (C.fullEnhancedSubcategory P : SSet) ≅
      ((C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory (fun x ↦ P x.val) : SSet) := by
  let i := fullEnhancedSubcategory.map (𝟙 C) (P := P) (Q := Q) h
  have hi : Subcomplex.range i ≤
      (C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory (fun x ↦ P x.val) := by
    apply (range_le_fullEnhancedSubcategory_iff _ _).mpr
    intro x
    rw [fullEnhancedSubcategory.map_app_coe]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp x.property
  let j := fullEnhancedSubcategory.map (C.fullEnhancedSubcategory Q).ι
    (P := fun x : (C.fullEnhancedSubcategory Q : SSet) _⦋0⦌ ↦ P x.val) (Q := P) (fun _ t ↦ t)
  have hj : j ≫ (C.fullEnhancedSubcategory P).ι =
      ((C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory
        (fun x ↦ P x.val)).ι ≫ (C.fullEnhancedSubcategory Q).ι :=
    fullEnhancedSubcategory.map_ι (P := fun x : (C.fullEnhancedSubcategory Q : SSet) _⦋0⦌ ↦ P x.val)
      (Q := P) (C.fullEnhancedSubcategory Q).ι (fun _ t ↦ t)
  refine ⟨Subcomplex.lift i hi, j, ?_, ?_⟩
  · apply (cancel_mono (C.fullEnhancedSubcategory P).ι).mp
    rw [Category.assoc, hj, ← Category.assoc, Subcomplex.lift_ι]
    simp [i]
  · apply (cancel_mono
      ((C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory (fun x ↦ P x.val)).ι).mp
    apply (cancel_mono (C.fullEnhancedSubcategory Q).ι).mp
    simp [i, hj]

@[reassoc (attr := simp)]
theorem nestedIso_hom_ι :
    (nestedIso h).hom ≫
      ((C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory (fun x ↦ P x.val)).ι =
    fullEnhancedSubcategory.map (𝟙 C) (P := P) (Q := Q) h :=
  by simp [nestedIso]

end fullEnhancedSubcategory

namespace indHull

variable {C : SSet.{u}} [C.Quasicategory] {S : Set (C _⦋0⦌)} {κ : Cardinal.{w}}

/-- The inclusion of the generating subcategory into the relative Ind category. -/
noncomputable def inclusion (S : Set (C _⦋0⦌)) (κ : Cardinal.{w}) :
    (C.fullEnhancedSubcategory (· ∈ S) : SSet) ⟶ (indHull S κ : SSet) :=
  fullEnhancedSubcategory.map (𝟙 C) (P := (· ∈ S)) (Q := IsIndObject S κ)
    (fun _ hx ↦ IsIndObject.of_mem hx)

@[reassoc (attr := simp)]
theorem inclusion_ι :
    inclusion S κ ≫ (indHull S κ).ι = (C.fullEnhancedSubcategory (· ∈ S)).ι := by
  simp [inclusion, indHull]

/-- An idempotent complete generating subcategory is recovered as the compact
part of the relative Ind category. The comparison lies over the given inclusion. -/
theorem exists_equivalence_compactObjects
    [HasCardinalFilteredColimits (indHull S κ : SSet) κ]
    [PreservesCardinalFilteredColimits (indHull S κ).ι κ]
    [IsIdempotentComplete (C.fullEnhancedSubcategory (· ∈ S) : SSet)]
    (hc : ∀ y ∈ S, IsCardinalCompact y κ) :
    ∃ e : Bicategory.Equivalence
        (⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩ : QCat)
        (⟨(indHull S κ : SSet).compactObjects κ, inferInstance⟩ : QCat),
      e.hom.hom ≫ ((indHull S κ : SSet).compactObjects κ).ι = inclusion S κ := by
  let P := fun x : (indHull S κ : SSet) _⦋0⦌ ↦ x.val ∈ S
  let i : (C.fullEnhancedSubcategory (· ∈ S) : SSet) ≅
      ((indHull S κ : SSet).fullEnhancedSubcategory P : SSet) :=
    fullEnhancedSubcategory.nestedIso (P := (· ∈ S)) (Q := IsIndObject S κ)
      (fun _ hx ↦ IsIndObject.of_mem hx)
  have : IsIdempotentComplete ((indHull S κ : SSet).fullEnhancedSubcategory P : SSet) :=
    (Retract.ofIso i.symm).isIdempotentComplete
  obtain ⟨e, he⟩ := (generates_indHull S κ).exists_equivalence_compactObjects
    (fun y hy ↦ (isCardinalCompact_iff hc y).mpr (hc _ hy))
  let A : QCat := ⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩
  let B : QCat := ⟨(indHull S κ : SSet).fullEnhancedSubcategory P, inferInstance⟩
  let f : A ⟶ B := ObjectProperty.homMk i.hom
  have hf : IsIso f := ⟨ObjectProperty.homMk i.inv, by ext1; exact i.hom_inv_id,
    by ext1; exact i.inv_hom_id⟩
  have hg := (QCat.IsCategoricalEquivalence.of_isIso f).comp
    ((QCat.isCategoricalEquivalence_iff_exists_equivalence _).mpr ⟨e, rfl⟩)
  obtain ⟨e', he'⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).mp hg
  refine ⟨e', ?_⟩
  rw [he']
  change (i.hom ≫ e.hom.hom) ≫ _ = _
  rw [Category.assoc, he]
  exact fullEnhancedSubcategory.nestedIso_hom_ι
    (P := (· ∈ S)) (Q := IsIndObject S κ) (fun _ hx ↦ IsIndObject.of_mem hx)

end indHull

end SSet
