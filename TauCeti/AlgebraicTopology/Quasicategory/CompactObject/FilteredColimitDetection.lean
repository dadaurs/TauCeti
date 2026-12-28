/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes

/-!
# Detecting the preservation of filtered colimits

A functor from a `κ`-accessible quasicategory preserves `κ`-filtered colimits if every object has
one presentation as a `κ`-filtered colimit of `κ`-compact objects that the functor preserves.

## Main results

* `SSet.IsCardinalAccessible.preservesCardinalFilteredColimits_of_forall_exists`.
-/

public section

open CategoryTheory Limits Simplicial

universe w u

namespace SSet.IsCardinalAccessible

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {κ : Cardinal.{w}}
  [IsCardinalAccessible C κ] [HasCardinalFilteredColimits D κ] {G : C ⟶ D}

/-- **Detection of filtered colimits.** A functor `G` out of a `κ`-accessible quasicategory
preserves `κ`-filtered colimits if every object is the cone point of a colimit cocone of a
`κ`-filtered diagram of `κ`-compact objects that `G` preserves. -/
theorem preservesCardinalFilteredColimits_of_forall_exists
    (h : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌))
      (_ : K.IsCardinalFiltered κ) (q : join K Δ[0] ⟶ C), IsColimitCocone q ∧
        (∀ k, IsCardinalCompact ((join.inl _ _ ≫ q).app _ k) κ) ∧
        Nonempty (HomotopyCategory.mk (yonedaEquiv (join.inr _ _ ≫ q)) ≅ HomotopyCategory.mk x) ∧
        IsColimitCocone (q ≫ G)) : PreservesCardinalFilteredColimits G κ := by
  refine preservesCardinalFilteredColimits_iff.2 fun x ↦ ?_
  obtain ⟨K, _, _, q, hq, hK, ⟨i⟩, hG⟩ := h x
  obtain ⟨p, hp⟩ : ∃ p : K ⟶ C.compactObjects κ, p ≫ (C.compactObjects κ).ι = join.inl _ _ ≫ q :=
    ⟨Subcomplex.lift _ (by
      rw [compactObjects_eq]
      exact (range_le_fullEnhancedSubcategory_iff _ _).2 hK), Subcomplex.lift_ι _ _⟩
  -- Move the colimit cocone to one with cone point `x`.
  have hq' := (isColimitCocone_iff_of_eq hp.symm).1 hq
  obtain ⟨a, ha, hx⟩ := hq'.exists_π_app_eq (x := x) (by
    refine eqToIso ?_ ≪≫ i
    rw [coslice.π_app, Equiv.apply_symm_apply])
  refine isColimit_pointwiseCocone_compactObjects ha ?_ ?_
  · rw [← hx, coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rw [← isColimitCocone_comp_iff]
    exact hq.comp_of_comp ((isColimitCocone_iff _).2 ha)
      (hp.symm.trans (coslice.objEquiv a).property.symm) hG

end SSet.IsCardinalAccessible
