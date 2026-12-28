/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Compact

/-!
# Fixed points of the relative Ind construction

A family is fixed by taking small κ-filtered colimits up to equivalence
exactly when it is replete and closed under those colimits. In an ambient
quasicategory admitting the colimits, this is also equivalent to repleteness,
existence in the subcategory, and preservation by its inclusion.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} {κ : Cardinal.{w}} {P : C _⦋0⦌ → Prop}

/-- Closed under small κ-filtered colimits computed in the ambient category. -/
@[expose]
def IsClosedUnderCardinalFilteredColimits (P : C _⦋0⦌ → Prop) (κ : Cardinal.{w}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    (p : K ⟶ C), (∀ k, P (p.app _ k)) →
    ∀ c, coslice.IsColimit p c → P ((coslice.π p).app _ c)

namespace IsClosedUnderCardinalFilteredColimits

variable (h : IsClosedUnderCardinalFilteredColimits P κ)

include h

/-- Minimality of the relative Ind subcategory amongst closed full subcategories. -/
theorem indHull_le [C.Quasicategory] (he : IsClosedUnderEquivalences P)
    {S : Set (C _⦋0⦌)} (hS : ∀ s ∈ S, P s) :
    indHull S κ ≤ C.fullEnhancedSubcategory P := by
  apply fullEnhancedSubcategory_mono
  intro x hx
  obtain ⟨K, _, _, p, hp, c, hc, ⟨i⟩⟩ := hx
  obtain ⟨e, he'⟩ := nonempty_iso_mk_iff.mp ⟨i.symm⟩
  exact isClosedUnderEquivalences_iff.mp he e he' (h p (fun k ↦ hS _ (hp k)) c hc)

variable [HasCardinalFilteredColimits C κ]

/-- Closed full subcategories inherit the colimits. -/
theorem hasCardinalFilteredColimits :
    HasCardinalFilteredColimits (C.fullEnhancedSubcategory P : SSet) κ where
  exists_isColimit _ _ _ p := by
    obtain ⟨d, hd⟩ := HasCardinalFilteredColimits.exists_isColimit κ
      (p ≫ (C.fullEnhancedSubcategory P).ι)
    obtain ⟨c, hc, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq P p d hd
      (h _ (fun k ↦ (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp
        (p.app _ k).property) d hd)
    exact ⟨c, hc⟩

/-- The inclusion preserves the inherited colimits. -/
theorem preservesCardinalFilteredColimits [C.Quasicategory] :
    PreservesCardinalFilteredColimits (C.fullEnhancedSubcategory P).ι κ where
  isColimit_map _ _ _ p q hq c hc := by
    rw [Category.id_comp] at hq
    subst q
    obtain ⟨d, hd⟩ := HasCardinalFilteredColimits.exists_isColimit κ
      (p ≫ (C.fullEnhancedSubcategory P).ι)
    exact (coslice.isColimit_map_fullEnhancedSubcategory_ι_iff P p d hd
      (h _ (fun k ↦ (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp
        (p.app _ k).property) d hd) c).mpr hc

end IsClosedUnderCardinalFilteredColimits

variable [C.Quasicategory]

/-- A fixed point of the relative Ind construction is exactly a replete family
closed under small κ-filtered colimits. -/
theorem indHull_eq_fullSubcategory_iff :
    indHull {x | P x} κ = C.fullEnhancedSubcategory P ↔
      IsClosedUnderEquivalences P ∧ IsClosedUnderCardinalFilteredColimits P κ := by
  constructor
  · intro he
    have h (x : C _⦋0⦌) : P x ↔ IsIndObject {x | P x} κ x := by
      rw [← mem_indHull_iff, he, mem_fullEnhancedSubcategory_obj_zero_iff]
    refine ⟨isClosedUnderEquivalences_iff.mpr fun x y e he hx ↦ (h y).mpr
      (isClosedUnderEquivalences_iff.mp isClosedUnderEquivalences_isIndObject e he
        ((h x).mp hx)), ?_⟩
    exact fun K hK hf p hp c hc ↦ (h _).mpr ⟨K, hK, hf, p, hp, c, hc, ⟨Iso.refl _⟩⟩
  · rintro ⟨he, h⟩
    exact le_antisymm (h.indHull_le he fun _ hx ↦ hx)
      (fullEnhancedSubcategory_mono fun _ hx ↦ IsIndObject.of_mem hx)

/-- For a replete full subcategory there is no difference between inheriting
ambient filtered colimits and admitting them with the inclusion preserving them. -/
theorem isClosedUnderCardinalFilteredColimits_iff [HasCardinalFilteredColimits C κ]
    (he : IsClosedUnderEquivalences P) :
    IsClosedUnderCardinalFilteredColimits P κ ↔
      HasCardinalFilteredColimits (C.fullEnhancedSubcategory P : SSet) κ ∧
      PreservesCardinalFilteredColimits (C.fullEnhancedSubcategory P).ι κ := by
  refine ⟨fun h ↦ ⟨h.hasCardinalFilteredColimits, h.preservesCardinalFilteredColimits⟩, ?_⟩
  rintro ⟨h, h'⟩ K _ _ p hp c hc
  let q := Subcomplex.lift p ((range_le_fullEnhancedSubcategory_iff P p).mpr hp)
  obtain ⟨d, hd⟩ := h.exists_isColimit q
  have hq : 𝟙 K ≫ q ≫ (C.fullEnhancedSubcategory P).ι = p := by
    rw [Category.id_comp, Subcomplex.lift_ι]
  apply (he.mem_apex_iff_of_isColimit (h'.isColimit_map hq hd) hc).mp
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_π]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp ((coslice.π q).app _ d).property

/-- A small compact family whose relative Ind subcategory is closed under
further filtered colimits produces an accessible subcategory at the same rank. -/
theorem indHull.isCardinalAccessible_of_closed [IsLocallySmall.{w} C]
    [HasCardinalFilteredColimits C κ] {S : Set (C _⦋0⦌)} [Small.{w} S]
    (hc : ∀ y ∈ S, IsCardinalCompact y κ) (hκ : κ.IsRegular)
    (h : IsClosedUnderCardinalFilteredColimits (IsIndObject S κ) κ) :
    IsCardinalAccessible (indHull S κ : SSet) κ := by
  have : HasCardinalFilteredColimits (indHull S κ : SSet) κ := h.hasCardinalFilteredColimits
  have : PreservesCardinalFilteredColimits (indHull S κ).ι κ := h.preservesCardinalFilteredColimits
  exact indHull.isCardinalAccessible hc hκ

end SSet
