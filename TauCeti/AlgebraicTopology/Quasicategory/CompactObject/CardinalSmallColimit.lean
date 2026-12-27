/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit

/-!
# Colimits of size less than `κ` in the quasicategory of `κ`-compact objects

Let `C` be a `κ`-accessible quasicategory with `κ`-small colimits. As a `κ`-small colimit of
`κ`-compact objects is `κ`-compact, the full subcategory `C^κ` of `κ`-compact objects has `κ`-small
colimits (`SSet.IsCardinalAccessible.hasCardinalSmallColimits_compactObjects`), and its inclusion in
`C` preserves them (`SSet.IsCardinalAccessible.preservesCardinalSmallColimits_compactObjects_ι`).

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.3.4.15.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet.IsCardinalAccessible

variable (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{w}) [IsCardinalAccessible C κ]
  [C.HasCardinalSmallColimits κ]

variable {C κ} in
/-- A `κ`-small diagram of `κ`-compact objects has a colimit, whose vertex is `κ`-compact. -/
theorem exists_isColimit_isCardinalCompact {Y : SSet.{u}} (hY : HasCardinalLT Y.N κ)
    (p : Y ⟶ C) (hp : ∀ y, IsCardinalCompact (p.app _ y) κ) :
    ∃ c, coslice.IsColimit p c ∧ IsCardinalCompact ((coslice.π _).app _ c) κ := by
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular C⟩
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
  obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ hY p
  exact ⟨c, hc, .of_isColimit hY hp hc⟩

/-- The `κ`-compact objects of a `κ`-accessible quasicategory with `κ`-small colimits have
`κ`-small colimits. -/
instance hasCardinalSmallColimits_compactObjects :
    (C.compactObjects κ : SSet).HasCardinalSmallColimits κ where
  exists_isColimit Y hY := by
    rw [compactObjects_eq]
    intro p
    obtain ⟨c, hc, hc'⟩ := exists_isColimit_isCardinalCompact hY
      (p ≫ (C.fullEnhancedSubcategory (IsCardinalCompact · κ)).ι)
      fun y ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (p.app _ y).property
    obtain ⟨d, hd, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq _ p c hc hc'
    exact ⟨d, hd⟩

/-- The inclusion of the `κ`-compact objects of a `κ`-accessible quasicategory with `κ`-small
colimits preserves `κ`-small colimits. -/
instance preservesCardinalSmallColimits_compactObjects_ι :
    PreservesCardinalSmallColimits (C.compactObjects κ).ι κ where
  isColimit_map Y hY := by
    rw [compactObjects_eq]
    rintro p _ rfl c h
    obtain ⟨t, ht, ht'⟩ := exists_isColimit_isCardinalCompact hY
      (p ≫ (C.fullEnhancedSubcategory (IsCardinalCompact · κ)).ι)
      fun y ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (p.app _ y).property
    exact (coslice.isColimit_map_fullEnhancedSubcategory_ι_iff _ p t ht ht' c).2 h

variable {C κ} in
/-- A functor to `C^κ` preserves `κ`-small colimits exactly when its composite with the inclusion of
`C^κ` in `C` does. -/
theorem preservesCardinalSmallColimits_comp_compactObjects_ι_iff {A : SSet.{u}}
    (f : A ⟶ (C.compactObjects κ : SSet)) :
    PreservesCardinalSmallColimits (f ≫ (C.compactObjects κ).ι) κ ↔
      PreservesCardinalSmallColimits f κ := by
  refine ⟨fun h ↦ ⟨fun K hK p q hq c hc ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have h' := h.isColimit_map hK (Category.id_comp _) hc
  subst hq
  revert f
  rw [compactObjects_eq]
  intro f _ h'
  refine coslice.isColimit_of_map_fullEnhancedSubcategory_ι _ _ _ (h'.of_val_eq ?_)
  rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
    join.map_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc]

end SSet.IsCardinalAccessible
