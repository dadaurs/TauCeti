/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram
public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Square
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.Adjunction

/-!
# Compact parts detect equivalences of adjoints

In an accessible quasicategory the full subcategory of compact objects
at the accessibility cardinal is a generating family. For an adjunction
between such categories whose left adjoint preserves compact objects,
the left adjoint is an equivalence exactly when its
restriction to compact objects is an equivalence.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace SSet

/-- A family containing a generating family also generates. -/
theorem GeneratesUnderCardinalFilteredColimits.mono {C : SSet.{u}} {κ : Cardinal.{w}}
    {S T : Set (C _⦋0⦌)} (hS : GeneratesUnderCardinalFilteredColimits S κ) (h : S ⊆ T) :
    GeneratesUnderCardinalFilteredColimits T κ := by
  rw [generatesUnderCardinalFilteredColimits_iff] at hS ⊢
  intro x
  obtain ⟨K, hK, hf, p, hp, c, hc, i⟩ := hS x
  exact ⟨K, hK, hf, p, fun k ↦ h (hp k), c, hc, i⟩

/-- In an accessible quasicategory the compact objects at the accessibility
cardinal generate under the corresponding filtered colimits. -/
theorem IsCardinalAccessible.generates_compactObjects (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{w}) [IsCardinalAccessible C κ] :
    GeneratesUnderCardinalFilteredColimits {x : C _⦋0⦌ | IsCardinalCompact x κ} κ := by
  obtain ⟨_, _, hc, hg⟩ := exists_generators (C := C) (κ := κ)
  exact hg.mono fun x hx ↦ hc x hx

/-- The compact inclusion is an isomorphism on mapping spaces. -/
instance rightMappingSpace.isIso_map_compactObjects_ι {C : SSet.{u}} {κ : Cardinal.{w}}
    (x y : (C.compactObjects κ : SSet) _⦋0⦌) :
    IsIso (map x y (C.compactObjects κ).ι) := by
  revert x y
  rw [compactObjects_eq]
  exact isIso_map_fullEnhancedSubcategory_ι _

namespace QCat

/-- The image of the compact inclusion generates an accessible quasicategory. -/
theorem generates_compactPartι (C : QCat.{u}) (κ : Cardinal.{w}) [IsCardinalAccessible C.obj κ] :
    GeneratesUnderCardinalFilteredColimits
      (Set.range ((compactPartι C κ).hom.app (.op ⦋0⦌))) κ := by
  apply (IsCardinalAccessible.generates_compactObjects C.obj κ).mono
  exact fun x hx ↦ ⟨⟨x, (mem_compactObjects_obj_zero_iff x).2 hx⟩, rfl⟩

/-- A categorical equivalence restricts to an equivalence through the
canonical functor on compact parts. -/
theorem IsCategoricalEquivalence.compactPartMap {C D : QCat.{u}} {κ : Cardinal.{w}}
    {F : C ⟶ D} (hF : IsCategoricalEquivalence F) (h : PreservesCompactObjects F κ) :
    IsCategoricalEquivalence (QCat.compactPartMap F h) := by
  obtain ⟨e, he⟩ := hF.compactObjects κ
  apply (isCategoricalEquivalence_iff_exists_equivalence _).2
  refine ⟨e, compactPart_hom_ext ?_⟩
  rw [QCat.compactPartMap_ι]
  ext1
  exact he

/-- The square of compact inclusions compares the two actions on mapping
spaces through isomorphisms. -/
theorem isWeakHomotopyEquivalence_map_compactPartMap_iff {C D : QCat.{u}} {κ : Cardinal.{w}}
    {F : C ⟶ D} (h : PreservesCompactObjects F κ) (x y : (compactPart C κ).obj _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (compactPartMap F h).hom) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y ((compactPartι C κ).hom ≫ F.hom)) := by
  have e : (compactPartι C κ).hom ≫ F.hom =
      (compactPartMap F h).hom ≫ (D.obj.compactObjects κ).ι :=
    congrArg (fun g : compactPart C κ ⟶ D ↦ g.hom) (compactPartMap_ι F h).symm
  rw [e, rightMappingSpace.map_comp]
  constructor
  · intro _
    infer_instance
  · intro _
    exact IsWeakHomotopyEquivalence.of_postcomp _ (rightMappingSpace.map _ _
      (D.obj.compactObjects κ).ι)

end QCat
end SSet

namespace CategoryTheory.Bicategory.Adjunction

open SSet.QCat

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {κ : Cardinal.{w}} [IsCardinalAccessible C.obj κ] [IsCardinalAccessible D.obj κ]

include adj

omit [IsCardinalAccessible D.obj κ] in
/-- Full faithfulness of a left adjoint can be tested on the maps of right
mapping spaces in its compact restriction. The target only needs to contain
the compact images. -/
theorem isFullyFaithful_left_iff_map_compactPartMap (h : PreservesCompactObjects F κ) :
    SSet.IsFullyFaithful F.hom ↔ ∀ x y,
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (compactPartMap F h).hom) := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := adj.rightAdjoint_preservesCardinalFilteredColimits_of_generators
    (IsCardinalAccessible.generates_compactObjects C.obj κ) κ (fun _ hx ↦ hx)
    ((preservesCompactObjects_iff _ _).1 h)
  refine (adj.isFullyFaithful_left_iff_map_comp (compactPartι C κ) (generates_compactPartι C κ)
    (fun x y ↦ ?_)).trans (forall_congr' fun x ↦ forall_congr' fun y ↦
      (isWeakHomotopyEquivalence_map_compactPartMap_iff h x y).symm)
  change IsWeakHomotopyEquivalence (rightMappingSpace.map x y (C.obj.compactObjects κ).ι)
  infer_instance

/-- **Detection on compact objects.** A left adjoint between accessible
quasicategories at the same cardinal is an equivalence precisely when its
restriction to compact objects is an equivalence, assuming the left adjoint
preserves compact objects. -/
theorem isCategoricalEquivalence_left_iff_compactPartMap (h : PreservesCompactObjects F κ) :
    QCat.IsCategoricalEquivalence F ↔ QCat.IsCategoricalEquivalence (compactPartMap F h) := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  have := (adj.rightAdjoint_preservesCardinalFilteredColimits_iff κ).2 h
  have hm (X : QCat.{u}) (x y : (compactPart X κ).obj _⦋0⦌) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (compactPartι X κ).hom) := by
    change IsWeakHomotopyEquivalence (rightMappingSpace.map x y (X.obj.compactObjects κ).ι)
    infer_instance
  exact ⟨fun hf ↦ hf.compactPartMap h, fun hf ↦
    adj.isCategoricalEquivalence_left_of_generatingSquare (compactPartι C κ)
      (generates_compactPartι C κ) (hm C) (compactPartι D κ) (generates_compactPartι D κ)
      (hm D) hf (eqToIso (compactPartMap_ι F h).symm)⟩

end CategoryTheory.Bicategory.Adjunction
