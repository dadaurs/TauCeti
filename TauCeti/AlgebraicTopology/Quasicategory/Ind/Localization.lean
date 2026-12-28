/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.IndCompletion
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex

/-!
# Relative Ind hulls as localizations at compact maps

A compact family with κ-small colimits which generates under small colimits
in a κ-presentable category has a relative Ind hull equal to the full
subcategory of objects local for the compact maps tested by this family.
In particular its closure under further filtered colimits follows.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

/-- Locality for compact maps can be checked on the terms of an Ind presentation. -/
theorem IsIndObject.isLocalObject {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{w}} {S : Set (C _⦋0⦌)} {x : C _⦋0⦌}
    (hx : IsIndObject S κ x) {W : Set (C _⦋1⦌)} (hW : HasCompactEndpoints W κ)
    (hS : ∀ y ∈ S, IsLocalObject W y) : IsLocalObject W x := by
  obtain ⟨K, _, _, p, hp, c, hc, ⟨i⟩⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hc.exists_π_app_eq i.symm
  exact hW.isLocalObject_of_isColimit hd fun k ↦ hS _ (hp k)

variable {C : SSet.{max w u}} [C.Quasicategory] {κ : Cardinal.{w}}
  [IsCardinalAccessible C κ] [HasColimitsOfSize.{w, u} C] {S : Set (C _⦋0⦌)}
  [EssentiallySmall.{w} (C.fullEnhancedSubcategory (· ∈ S) : SSet).HomotopyCategory]
  [HasCardinalSmallColimits (C.fullEnhancedSubcategory (· ∈ S) : SSet) κ]
  (hc : ∀ x ∈ S, IsCardinalCompact x κ)
  (hg : ∀ x : C _⦋0⦌, ∃ K : SSet.{max w u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
    ∃ p : K ⟶ C, (∀ k, p.app _ k ∈ S) ∧ ∃ c, coslice.IsColimit p c ∧
      Nonempty (mk x ≅ mk ((coslice.π p).app _ c)))

include hc hg

/-- Orthogonality to the compact local equivalences characterizes membership in the hull. -/
theorem isIndObject_iff_isLocalObject (x : C _⦋0⦌) :
    IsIndObject S κ x ↔ IsLocalObject (compactLocalEquivalences (· ∈ S) κ) x := by
  let W := compactLocalEquivalences (· ∈ S) κ
  have hW := hasCompactEndpoints_compactLocalEquivalences (· ∈ S) κ
  refine ⟨fun h ↦ h.isLocalObject hW (fun _ ↦ isLocalObject_compactLocalEquivalences κ), ?_⟩
  intro hx
  let y : (localObjects W : SSet) _⦋0⦌ := ⟨x, (mem_localObjects_obj_zero_iff _).mpr hx⟩
  obtain ⟨_, _, h⟩ := isCardinalAccessible_localObjects_compactLocalEquivalences
    (P := (· ∈ S)) hc hg
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
  have : PreservesCardinalFilteredColimits (localObjects W).ι κ :=
    hW.preservesCardinalFilteredColimits
  have hy : IsIndObject {z : (localObjects W : SSet) _⦋0⦌ | z.val ∈ S} κ y :=
    (generatesUnderCardinalFilteredColimits_iff _ _).mp h y
  exact hy.map (localObjects W).ι (fun _ hz ↦ hz)

/-- The relative hull is the actual full subcategory of local objects. -/
theorem indHull_eq_localObjects :
    indHull S κ = localObjects (compactLocalEquivalences (· ∈ S) κ) :=
  congrArg C.fullEnhancedSubcategory
    (funext fun x ↦ propext (isIndObject_iff_isLocalObject hc hg x))

/-- The relative hull is closed under a second application of filtered colimits. -/
theorem isClosedUnderCardinalFilteredColimits_isIndObject :
    IsClosedUnderCardinalFilteredColimits (IsIndObject S κ) κ := by
  intro K _ _ p hp c h
  apply (isIndObject_iff_isLocalObject hc hg _).mpr
  exact (hasCompactEndpoints_compactLocalEquivalences (· ∈ S) κ).isLocalObject_of_isColimit h
    fun k ↦ (isIndObject_iff_isLocalObject hc hg _).mp (hp k)

/-- The relative Ind hull is accessible at the original cardinal, even if
the family of vertices itself is large. -/
theorem indHull.isCardinalAccessible_of_generates :
    IsCardinalAccessible (indHull S κ : SSet) κ := by
  generalize_proofs h
  revert h
  erw [indHull_eq_localObjects hc hg]
  intro
  exact (isCardinalAccessible_localObjects_compactLocalEquivalences (P := (· ∈ S)) hc hg).1

/-- The relative Ind hull is presentable. -/
theorem indHull.isPresentable :
    IsPresentable.{w, u} (indHull S κ : SSet) := by
  generalize_proofs h
  revert h
  erw [indHull_eq_localObjects hc hg]
  intro
  exact (hasCompactEndpoints_compactLocalEquivalences (· ∈ S) κ).isPresentable_localObjects
    (C := ⟨C, inferInstance⟩)

/-- The inclusion has a reflector, which is the localization at exactly
the edges seen as equivalences by all objects of the hull. -/
theorem indHull.exists_isLocalization :
    ∃ (F : (⟨C, inferInstance⟩ : QCat) ⟶ ⟨indHull S κ, inferInstance⟩)
      (_ : Bicategory.Adjunction F (ObjectProperty.homMk (indHull S κ).ι)),
      compactLocalEquivalences (· ∈ S) κ ⊆ localEquivalences (indHull S κ) ∧
      invertedEdges F.hom = localEquivalences (indHull S κ) ∧
      IsLocalization F.hom (localEquivalences (indHull S κ)) := by
  generalize_proofs h
  revert h
  erw [indHull_eq_localObjects hc hg]
  intro
  have hw := hasCompactEndpoints_compactLocalEquivalences (· ∈ S) κ
  exact hw.exists_isLocalization_localEquivalences
    (C := ⟨C, inferInstance⟩)

end SSet
