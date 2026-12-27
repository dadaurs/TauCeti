/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Final
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Join
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Comma simplicial sets of full subcategories

Let `S` be the full enhanced subcategory of a simplicial set `D` on the vertices satisfying `P`,
and `y` a vertex of `S`. The coslice `S_{y/}` is the base change of `D_{y/}` along the inclusion of
`S` (`SSet.coslice.isPullback_map_fullEnhancedSubcategory_ι`). Hence the comma simplicial sets of a
map `f : K ⟶ S` are those of the composite `K ⟶ D` (`SSet.comma.fullSubcategoryIso`), and finality
of `f` can be tested in `D` (`SSet.isFinal_iff_of_fullEnhancedSubcategory`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.11 and Theorem 4.1.3.1.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet

variable {D K : SSet.{u}} (P : D _⦋0⦌ → Prop)

/-- The coslice of a full enhanced subcategory `S` of `D` under a vertex is the base change to `S`
of the coslice of `D`. -/
theorem coslice.isPullback_map_fullEnhancedSubcategory_ι
    (y : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    IsPullback (coslice.map (𝟙 _) (D.fullEnhancedSubcategory P).ι (by simp [const_comp]) :
        coslice (const y : Δ[0] ⟶ _) ⟶
          coslice (const ((D.fullEnhancedSubcategory P).ι.app _ y) : Δ[0] ⟶ D))
      (coslice.π _) (coslice.π _) (D.fullEnhancedSubcategory P).ι := by
  refine ⟨⟨coslice.map_π _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ coslice.homEquiv.symm
    ⟨Subcomplex.lift (coslice.homEquiv s.fst).val ?_, ?_⟩) ?_ ?_ ?_⟩⟩
  · rw [join.range_le_fullEnhancedSubcategory_iff, (coslice.homEquiv s.fst).property,
      ← coslice.comp_π, s.condition]
    refine ⟨(range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦ ?_,
      (range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦ ?_⟩
    · simpa using (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 y.property
    · exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (s.snd.app _ z).property
  · rw [← cancel_mono (D.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι,
      (coslice.homEquiv s.fst).property, const_comp]
  · intro s
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      Subcomplex.lift_ι]
  · intro s
    rw [← cancel_mono (D.fullEnhancedSubcategory P).ι, coslice.comp_π, Equiv.apply_symm_apply,
      Category.assoc, Subcomplex.lift_ι, ← coslice.comp_π, s.condition]
  · intro s m hm _
    apply coslice.hom_ext
    rw [← cancel_mono (D.fullEnhancedSubcategory P).ι, Equiv.apply_symm_apply, Subcomplex.lift_ι,
      ← hm, coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]

/-- The comma simplicial sets of a map to a full enhanced subcategory of `D` are those of the
composite map to `D`. -/
noncomputable def comma.fullSubcategoryIso (f : K ⟶ D.fullEnhancedSubcategory P)
    (y : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    comma f y ≅ comma (f ≫ (D.fullEnhancedSubcategory P).ι)
      ((D.fullEnhancedSubcategory P).ι.app _ y) :=
  ((comma.isPullback f y).flip.paste_horiz
    (coslice.isPullback_map_fullEnhancedSubcategory_ι P y).flip.flip).isoIsPullback _ _
      (comma.isPullback _ _).flip

/-- Finality of a map to a full enhanced subcategory of `D` can be tested in `D`. -/
theorem isFinal_iff_of_fullEnhancedSubcategory (f : K ⟶ D.fullEnhancedSubcategory P) :
    IsFinal f ↔ ∀ y : D _⦋0⦌, P y →
      IsWeaklyContractible (comma (f ≫ (D.fullEnhancedSubcategory P).ι) y) := by
  rw [isFinal_iff]
  refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
  · let y' : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌ :=
      ⟨y, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hy⟩
    have := h y'
    exact .of_iso (comma.fullSubcategoryIso P f y')
  · have := h ((D.fullEnhancedSubcategory P).ι.app _ y)
      ((mem_fullEnhancedSubcategory_obj_zero_iff P _).1 y.property)
    exact .of_iso (comma.fullSubcategoryIso P f y).symm

end SSet
