/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.GeneratorTest
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Reflection

/-!
# Compact objects in the image of a reflector

A reflective localization preserving κ-compact objects has compact part
given by the retract closure of the reflected compact generators. We can
recognize these retracts in the ambient category even when the inclusion
does not preserve compact objects.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {κ : Cardinal.{w}} {S : Set (C.obj _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (hF : QCat.PreservesCompactObjects F κ)
    (hc : ∀ x ∈ S, IsCardinalCompact x κ)

include adj hS hF hc

/-- The compact part of an essentially surjective left adjoint's target is
the retract closure of the images of the compact generators. -/
theorem compactObjects_eq_retractClosure_image [(SSet.mapHomotopyCategory F.hom).EssSurj] :
    D.obj.compactObjects κ =
      D.obj.fullEnhancedSubcategory (retractClosure (· ∈ ((fun x ↦ F.hom.app _ x) '' S))) := by
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  apply (hS.image F.hom).compactObjects_eq_retractClosure
  rintro _ ⟨x, hx, rfl⟩
  exact (QCat.preservesCompactObjects_iff _ _).1 hF x (hc x hx)

omit hF in
/-- For an essentially surjective left adjoint, the compact part of the target
determines whether the right adjoint preserves κ-filtered colimits. -/
theorem rightAdjoint_preservesCardinalFilteredColimits_iff_compactObjects_eq_retractClosure
    [(SSet.mapHomotopyCategory F.hom).EssSurj] [SSet.HasCardinalFilteredColimits C.obj κ]
    [SSet.HasCardinalFilteredColimits D.obj κ] :
    SSet.PreservesCardinalFilteredColimits G.hom κ ↔
      D.obj.compactObjects κ =
        D.obj.fullEnhancedSubcategory (retractClosure (· ∈ ((fun x ↦ F.hom.app _ x) '' S))) := by
  rw [adj.rightAdjoint_preservesCardinalFilteredColimits_iff_of_generators hS κ hc]
  refine ⟨fun h ↦ adj.compactObjects_eq_retractClosure_image hS
    ((hS.preservesCompactObjects_iff hc F).2 h) hc, fun h x hx ↦ ?_⟩
  rw [← mem_compactObjects_obj_zero_iff, h, mem_fullEnhancedSubcategory_obj_zero_iff]
  exact le_retractClosure _ _ ⟨x, hx, rfl⟩

variable [SSet.IsFullyFaithful G.hom]

/-- Compactness in the reflective subcategory is detected by retracts
of reflected generators, taken in the ambient homotopy category. -/
theorem isCardinalCompact_iff_retract_reflection (y : D.obj _⦋0⦌) :
    IsCardinalCompact y κ ↔ ∃ x ∈ S,
      Nonempty (Retract (SSet.HomotopyCategory.mk (G.hom.app _ y))
        (SSet.HomotopyCategory.mk (G.hom.app _ (F.hom.app _ x)))) := by
  have := adj.essSurj_of_isFullyFaithful_right
  rw [← mem_compactObjects_obj_zero_iff, adj.compactObjects_eq_retractClosure_image hS hF hc,
    mem_fullEnhancedSubcategory_obj_zero_iff, retractClosure_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, ⟨r⟩⟩
    exact ⟨x, hx, ⟨r.map (SSet.mapHomotopyCategory G.hom)⟩⟩
  · rintro ⟨x, hx, ⟨r⟩⟩
    let T := SSet.mapHomotopyCategory G.hom
    let s : Retract (T.obj (SSet.HomotopyCategory.mk y))
        (T.obj (SSet.HomotopyCategory.mk (F.hom.app _ x))) := r
    exact ⟨_, ⟨x, hx, rfl⟩, ⟨⟨T.preimage s.i, T.preimage s.r,
      T.map_injective (by simp)⟩⟩⟩

/-- The inclusion preserves compact objects precisely when the reflection
of every compact generator is still compact in the ambient category. -/
theorem preservesCompactObjects_right_iff_reflections :
    QCat.PreservesCompactObjects G κ ↔
      ∀ x ∈ S, IsCardinalCompact (G.hom.app _ (F.hom.app _ x)) κ := by
  rw [QCat.preservesCompactObjects_iff]
  refine ⟨fun h x hx ↦ h _ ((QCat.preservesCompactObjects_iff _ _).1 hF x (hc x hx)),
    fun h y hy ↦ ?_⟩
  obtain ⟨x, hx, ⟨r⟩⟩ := (adj.isCardinalCompact_iff_retract_reflection hS hF hc y).1 hy
  have := h x hx
  exact IsCardinalCompact.of_retract r

end CategoryTheory.Bicategory.Adjunction
