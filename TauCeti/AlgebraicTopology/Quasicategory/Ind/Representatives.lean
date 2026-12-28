/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Hull
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Representatives

/-!
# Replacing generators of a relative Ind category

Equivalent representatives suffice even for diagrams with arbitrary higher
coherences. Choose a single endofunctor naturally equivalent to the identity
that performs all replacements simultaneously.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory] {S T : Set (C _⦋0⦌)} {κ : Cardinal.{w}}

/-- Enlarging a family up to equivalence enlarges its relative Ind category. -/
theorem indHull_le_of_representatives
    (h : ∀ x ∈ S, ∃ y ∈ T, ∃ e : Edge x y, e.IsEquivalence) :
    indHull S κ ≤ indHull T κ := by
  classical
  have hv (x : C _⦋0⦌) : ∃ y, (x ∈ S → y ∈ T) ∧ ∃ e : Edge x y, e.IsEquivalence := by
    by_cases hx : x ∈ S
    · obtain ⟨y, hy, e⟩ := h x hx
      exact ⟨y, fun _ ↦ hy, e⟩
    · exact ⟨x, fun hs ↦ (hx hs).elim, Edge.id x, Edge.isEquivalence_id x⟩
  choose v hv he using hv
  obtain ⟨F, hF, e, hE⟩ := exists_isEquivalence_of_vertices (𝟙 C) v he
  let H := ihomEdgeEquiv (𝟙 C) F e
  have hH (x : C _⦋0⦌) : (H.component x).IsEquivalence := by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff]
    simpa only [H, Equiv.symm_apply_apply] using hE.map (evalAt x C)
  have : PreservesCardinalFilteredColimits F κ :=
    (preservesCardinalFilteredColimits_iff_of_pointwiseEquivalence H hH κ).mp inferInstance
  apply fullEnhancedSubcategory_mono
  intro x hx
  have hi := (hH x).isIso_homotopyCategoryHomMk
  exact (IsIndObject.map hx F (U := T) (fun y hy ↦ (hF y).symm ▸ hv y hy)).of_iso
    (asIso (homMk (H.component x))).symm

/-- Generation is invariant under replacing generators by equivalent vertices. -/
theorem GeneratesUnderCardinalFilteredColimits.of_representatives
    (hS : GeneratesUnderCardinalFilteredColimits S κ)
    (h : ∀ x ∈ S, ∃ y ∈ T, ∃ e : Edge x y, e.IsEquivalence) :
    GeneratesUnderCardinalFilteredColimits T κ :=
  indHull_eq_top_iff.mp (top_unique
    ((indHull_eq_top_iff.mpr hS).ge.trans (indHull_le_of_representatives h)))

/-- Every essentially small generating subcategory can be replaced by a
small family inside it without changing the relative Ind subcategory. -/
theorem exists_small_indHull_generators (S : Set (C _⦋0⦌))
    [EssentiallySmall.{w} (C.fullEnhancedSubcategory (· ∈ S) : SSet).HomotopyCategory] :
    ∃ T ⊆ S, Small.{w} T ∧ ∀ κ : Cardinal.{w}, indHull T κ = indHull S κ := by
  let A := C.fullEnhancedSubcategory (· ∈ S)
  obtain ⟨R, hR, hr⟩ := exists_small_representatives.{w} (A : SSet)
  let T := (fun x : (A : SSet) _⦋0⦌ ↦ x.val) '' R
  have ht : T ⊆ S := by
    rintro _ ⟨x, _, rfl⟩
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).mp x.property
  refine ⟨T, ht, inferInstance, fun κ ↦ le_antisymm (indHull_mono ht)
    (indHull_le_of_representatives ?_)⟩
  intro x hx
  let a : (A : SSet) _⦋0⦌ := ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).mpr hx⟩
  obtain ⟨b, hb, e, he⟩ := hr a
  exact ⟨_, ⟨b, hb, rfl⟩, e.map A.ι, he.map _⟩

end SSet
