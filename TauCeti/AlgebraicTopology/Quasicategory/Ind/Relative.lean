/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Hull
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit

/-!
# Relative Ind presentations inside full subcategories

A replete full subcategory containing the generators inherits any ambient
presentation of one of its objects. In particular the relative Ind category
is generated internally by the original family, without assuming existence
of other filtered colimits.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory] {S : Set (C _⦋0⦌)} {κ : Cardinal.{w}}
  {P : C _⦋0⦌ → Prop}

/-- A presentation in the ambient quasicategory lifts to any replete full
subcategory containing both the object and the generators. -/
theorem IsIndObject.lift (hP : IsClosedUnderEquivalences P) (hS : ∀ s ∈ S, P s)
    (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌)
    (hx : IsIndObject S κ x.val) :
    IsIndObject {y : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌ | y.val ∈ S} κ x := by
  obtain ⟨K, hK, hf, p, hp, d, hd, ⟨i⟩⟩ := hx
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.mp ⟨i⟩
  have h := isClosedUnderEquivalences_iff.mp hP e he
    ((mem_fullEnhancedSubcategory_obj_zero_iff P _).mp x.property)
  obtain ⟨q, hq, c, hc, heq⟩ := coslice.exists_lift_isColimit P p (fun k ↦ hS _ (hp k)) d hd h
  refine ⟨K, hK, hf, q, ?_, c, hc, ?_⟩
  · rw [Category.id_comp] at hq
    rw [← hq] at hp
    exact hp
  · refine ⟨(mapHomotopyCategory (C.fullEnhancedSubcategory P).ι).preimageIso ?_⟩
    rw [← heq, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_π] at i
    exact i

/-- If the inclusion preserves filtered colimits, membership in the relative
Ind subcategory can be computed on either side of the inclusion. -/
theorem isIndObject_fullSubcategory_iff (hP : IsClosedUnderEquivalences P)
    (hS : ∀ s ∈ S, P s)
    [PreservesCardinalFilteredColimits (C.fullEnhancedSubcategory P).ι κ]
    (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    IsIndObject {y : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌ | y.val ∈ S} κ x ↔
      IsIndObject S κ x.val :=
  ⟨fun h ↦ h.map (C.fullEnhancedSubcategory P).ι fun _ hy ↦ hy, IsIndObject.lift hP hS x⟩

/-- The original family generates the relative Ind subcategory internally. -/
theorem generates_indHull (S : Set (C _⦋0⦌)) (κ : Cardinal.{w}) :
    GeneratesUnderCardinalFilteredColimits
      {y : (indHull S κ : SSet) _⦋0⦌ | y.val ∈ S} κ := by
  rw [generatesUnderCardinalFilteredColimits_iff]
  exact fun x ↦ IsIndObject.lift isClosedUnderEquivalences_isIndObject
    (fun _ hs ↦ IsIndObject.of_mem hs) x ((mem_indHull_iff _).mp x.property)

omit [C.Quasicategory] in
/-- The generators of the relative Ind subcategory still form a small family. -/
theorem small_indHull_generators (S : Set (C _⦋0⦌)) [Small.{w} S] (κ : Cardinal.{w}) :
    Small.{w} {y : (indHull S κ : SSet) _⦋0⦌ | y.val ∈ S} :=
  small_of_injective (f := fun y : {y : (indHull S κ : SSet) _⦋0⦌ | y.val ∈ S} ↦
    (⟨y.val.val, y.property⟩ : S)) (fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun s : S ↦ s.val) h)))

end SSet
