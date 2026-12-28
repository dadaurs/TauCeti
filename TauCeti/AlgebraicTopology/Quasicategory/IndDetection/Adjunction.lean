/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Generators
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Detecting fully faithful adjoints on generators

When the right adjoint preserves the filtered colimits in a presentation,
both composites preserve them. Thus invertibility of the unit or counit can be
tested just at the generators. For a fully faithful adjoint this yields a test
for equivalence by containment of the generators in its essential image.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

private theorem isIso_app_transport_iff {A B : Type*} [Category* A] [Category* B]
    {L L' R R' : A ⥤ B} (α : L ⟶ R) (h : L' = L) (k : R = R') (x : A) :
    IsIso (α.app x) ↔ IsIso ((eqToHom h ≫ α ≫ eqToHom k).app x) := by
  rw [NatTrans.comp_app, NatTrans.comp_app, isIso_comp_left_iff, isIso_comp_right_iff]

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {κ : Cardinal.{w}} [SSet.PreservesCardinalFilteredColimits G.hom κ]
    {S : Set (C.obj _⦋0⦌)} {T : Set (D.obj _⦋0⦌)}

/-- The left adjoint is fully faithful precisely when the unit is invertible
on a generating family of the source. -/
theorem isFullyFaithful_left_iff_isIso_unit_on_generators
    (hS : GeneratesUnderCardinalFilteredColimits S κ) :
    SSet.IsFullyFaithful F.hom ↔
      ∀ x ∈ S, IsIso (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x)) := by
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  have : SSet.PreservesCardinalFilteredColimits (F ≫ G).hom κ :=
    SSet.PreservesCardinalFilteredColimits.comp F.hom G.hom
  have : SSet.PreservesCardinalFilteredColimits (𝟙 C : C ⟶ C).hom κ :=
    SSet.PreservesCardinalFilteredColimits.id
  erw [adj.isFullyFaithful_left_iff_isIso_unit, hS.isIso_iff adj.unit,
    adj.mapHomotopyCategory_unit]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ isIso_app_transport_iff _ _ _ _

/-- The right adjoint is fully faithful precisely when the counit is invertible
on a generating family of the target. -/
theorem isFullyFaithful_right_iff_isIso_counit_on_generators
    (hT : GeneratesUnderCardinalFilteredColimits T κ) :
    SSet.IsFullyFaithful G.hom ↔
      ∀ y ∈ T, IsIso (adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk y)) := by
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  have : SSet.PreservesCardinalFilteredColimits (G ≫ F).hom κ :=
    SSet.PreservesCardinalFilteredColimits.comp G.hom F.hom
  have : SSet.PreservesCardinalFilteredColimits (𝟙 D : D ⟶ D).hom κ :=
    SSet.PreservesCardinalFilteredColimits.id
  erw [adj.isFullyFaithful_right_iff_isIso_counit, hT.isIso_iff adj.counit,
    adj.mapHomotopyCategory_counit]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ isIso_app_transport_iff _ _ _ _

include adj in
/-- If the right adjoint preserves the indicated filtered colimits, a fully faithful
left adjoint is an equivalence exactly when its essential image contains the generators. -/
theorem isCategoricalEquivalence_left_iff_of_isFullyFaithful
    [SSet.IsFullyFaithful F.hom] (hT : GeneratesUnderCardinalFilteredColimits T κ) :
    QCat.IsCategoricalEquivalence F ↔
      ∀ y ∈ T, (SSet.mapHomotopyCategory F.hom).essImage (HomotopyCategory.mk y) := by
  constructor
  · intro h y _
    have := h.isEquivalence_mapHomotopyCategory
    exact Functor.EssSurj.mem_essImage _ _
  · intro h
    have := (adj.isFullyFaithful_right_iff_isIso_counit_on_generators hT).2
      fun y hy ↦ (adj.mapHomotopyCategory.isIso_counit_app_iff_mem_essImage).2 (h y hy)
    have := adj.isIso_unit_of_isFullyFaithful
    have := adj.isIso_counit_of_isFullyFaithful
    exact (QCat.isCategoricalEquivalence_iff_exists_equivalence F).2
      ⟨.mkOfAdjointifyCounit (asIso adj.unit) (asIso adj.counit), rfl⟩

/-- A left adjoint is an equivalence if and only if the unit is invertible
on the generators and their images generate the target. -/
theorem isCategoricalEquivalence_left_iff_of_generates
    (hS : GeneratesUnderCardinalFilteredColimits S κ) :
    QCat.IsCategoricalEquivalence F ↔
      (∀ x ∈ S, IsIso (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x))) ∧
        GeneratesUnderCardinalFilteredColimits ((fun x ↦ F.hom.app _ x) '' S) κ := by
  rw [← adj.isFullyFaithful_left_iff_isIso_unit_on_generators hS]
  constructor
  · intro h
    have := h.isEquivalence_mapHomotopyCategory
    have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
    exact ⟨h.isFullyFaithful, hS.image F.hom⟩
  · rintro ⟨_, hg⟩
    apply (adj.isCategoricalEquivalence_left_iff_of_isFullyFaithful hg).2
    rintro _ ⟨x, _, rfl⟩
    exact ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩

include adj in
/-- A reflective inclusion preserving filtered colimits is an equivalence if
and only if the chosen generators belong to the reflective subcategory. -/
theorem isCategoricalEquivalence_right_iff_of_isFullyFaithful
    [SSet.IsFullyFaithful G.hom] (hS : GeneratesUnderCardinalFilteredColimits S κ) :
    QCat.IsCategoricalEquivalence G ↔
      ∀ x ∈ S, (SSet.mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk x) := by
  constructor
  · intro h x _
    have := h.isEquivalence_mapHomotopyCategory
    exact Functor.EssSurj.mem_essImage _ _
  · intro h
    have := (adj.isFullyFaithful_left_iff_isIso_unit_on_generators hS).2
      fun x hx ↦ (adj.mapHomotopyCategory.isIso_unit_app_iff_mem_essImage).2 (h x hx)
    have := adj.isIso_unit_of_isFullyFaithful
    have := adj.isIso_counit_of_isFullyFaithful
    exact (QCat.isCategoricalEquivalence_iff_exists_equivalence G).2
      ⟨.mkOfAdjointifyCounit (asIso adj.counit).symm (asIso adj.unit).symm, rfl⟩

end CategoryTheory.Bicategory.Adjunction
