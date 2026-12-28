/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.IdVertex

/-!
# Compactness in a relative Ind subcategory

For an inclusion preserving small κ-filtered colimits, ambient compactness
implies compactness in the full subcategory. The converse holds on the
relative Ind category of a family of ambient compact objects. If the family
is small this gives accessibility at the original cardinal.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{w}}

/-- A full subcategory inclusion preserving κ-filtered colimits reflects
κ-compact objects. The identity on a vertex is a universal arrow. -/
theorem IsCardinalCompact.of_fullSubcategory (P : C _⦋0⦌ → Prop)
    [HasCardinalFilteredColimits (C.fullEnhancedSubcategory P : SSet) κ]
    [PreservesCardinalFilteredColimits (C.fullEnhancedSubcategory P).ι κ]
    (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌)
    (hx : IsCardinalCompact x.val κ) : IsCardinalCompact x κ := by
  let i := (C.fullEnhancedSubcategory P).ι
  have h := comma.isInitialVertex_idVertex i x
    (comma.hasLiftingProperty_boundary_toCoslice_fullEnhancedSubcategory_ι P _)
  have : IsCardinalCompact (i.app _ x) κ := hx
  simpa only [comma.π_app_idVertex] using h.isCardinalCompact_of_comma (κ := κ)

namespace indHull

variable {S : Set (C _⦋0⦌)} (hc : ∀ y ∈ S, IsCardinalCompact y κ)

include hc in
/-- An internally compact object is ambiently compact, even without knowing
that the inclusion preserves filtered colimits. -/
theorem isCardinalCompact_val (x : (indHull S κ : SSet) _⦋0⦌) (hx : IsCardinalCompact x κ) :
    IsCardinalCompact x.val κ := by
  obtain ⟨K, _, _, p, hp, c, hd, ⟨i⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff _ _).mp (generates_indHull S κ) x
  have : IsCardinalCompact ((coslice.π p).app _ c) κ :=
    IsCardinalCompact.of_retract (Retract.ofIso i.symm)
  obtain ⟨k, ⟨r⟩⟩ := IsCardinalCompact.exists_retract κ hd
  have := hc _ (hp k)
  exact IsCardinalCompact.of_retract (y := (p.app _ k).val)
    (((Retract.ofIso i).trans r).map (mapHomotopyCategory (indHull S κ).ι))

variable [HasCardinalFilteredColimits (indHull S κ : SSet) κ]
    [PreservesCardinalFilteredColimits (indHull S κ).ι κ]

include hc

/-- The inclusion identifies compact objects at the same cardinal. -/
theorem isCardinalCompact_iff (x : (indHull S κ : SSet) _⦋0⦌) :
    IsCardinalCompact x κ ↔ IsCardinalCompact x.val κ :=
  ⟨isCardinalCompact_val hc x,
    @IsCardinalCompact.of_fullSubcategory C _ κ (IsIndObject S κ)
      (inferInstanceAs (HasCardinalFilteredColimits (indHull S κ : SSet) κ))
      (inferInstanceAs (PreservesCardinalFilteredColimits (indHull S κ).ι κ)) x⟩

/-- A small family of compact objects presents its relative Ind subcategory
as a κ-accessible quasicategory when filtered colimits exist and are inherited. -/
theorem isCardinalAccessible (hκ : κ.IsRegular) [Small.{w} S] [IsLocallySmall.{w} C] :
    IsCardinalAccessible (indHull S κ : SSet) κ where
  isRegular := hκ
  isLocallySmall := isLocallySmall_fullEnhancedSubcategory C (IsIndObject S κ)
  hasCardinalFilteredColimits := inferInstance
  exists_generators := ⟨_, small_indHull_generators S κ,
    fun x hx ↦ (isCardinalCompact_iff hc x).mpr (hc _ hx), generates_indHull S κ⟩

end indHull

end SSet
