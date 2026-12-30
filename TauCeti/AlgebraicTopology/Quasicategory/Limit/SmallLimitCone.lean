/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalLimit
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit

/-!
# Small limits as limit cones of opposite shapes

Limit cones of shape `Jᵒᵖ` are, by definition, colimit cocones of shape `J` in the opposite
simplicial set. We compare this with the class `SSet.HasLimitsOfSize`.

## Main results

* `SSet.HasLimitsOfSize.hasLimitCones`: limits of size `w` give limit cones of all small shapes.
* `SSet.hasLimitsOfSize_of_hasLimitCones`: the converse.
* `SSet.preservesLimitsOfSize_of_exists_isLimitCone_comp`: a functor preserves small limits if every
  small diagram has a limit cone which the functor preserves.
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

variable {C D : SSet.{max w u}}

/-- A simplicial set with limits of size `w` has limit cones of all small shapes. -/
theorem HasLimitsOfSize.hasLimitCones [C.HasLimitsOfSize.{w, u}] (J : SSet.{max w u})
    [Small.{w} (Σ n : ℕ, J _⦋n⦌)] : HasLimitCones J C := by
  refine hasLimitCones_iff.2 fun d ↦ ?_
  obtain ⟨φ, h, hφ⟩ := (exists_isColimitCocone_iff (opTranspose d)).2
    (HasColimitsOfSize.exists_isColimit_of_small.{w, u} _)
  refine ⟨opTranspose.symm φ, opTranspose.injective ?_, ?_⟩
  · rw [opTranspose_map_comp, Equiv.apply_symm_apply, h]
  · rwa [isLimitCone_iff, Equiv.apply_symm_apply]

/-- A simplicial set with limit cones of all small shapes has limits of size `w`. -/
theorem hasLimitsOfSize_of_hasLimitCones
    (h : ∀ K : SSet.{w}, HasLimitCones (uliftFunctor.{u}.obj K) C) : C.HasLimitsOfSize.{w, u} := by
  refine hasColimitsOfSize_op_iff.1 ⟨fun K p ↦ (exists_isColimitCocone_iff p).1 ?_⟩
  obtain ⟨χ, hχ, hχ'⟩ := hasLimitCones_iff.1 (h K) (opTranspose.symm p)
  exact ⟨opTranspose χ, by rw [← opTranspose_map_comp, hχ, Equiv.apply_symm_apply],
    isLimitCone_iff.1 hχ'⟩

/-- A functor preserves limits of size `w` if every small diagram has a limit cone which the functor
preserves. -/
theorem preservesLimitsOfSize_of_exists_isLimitCone_comp [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (h : ∀ (K : SSet.{w}) (d : (uliftFunctor.{u}.obj K).op ⟶ C),
      ∃ χ : (join (uliftFunctor.{u}.obj K) Δ[0]).op ⟶ C,
        opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ ∧ IsLimitCone (χ ≫ F)) :
    PreservesLimitsOfSize.{w, u} F := by
  refine (preservesColimitsOfSize_op_iff F).1 ⟨fun K p q hq c hc ↦ ?_⟩
  obtain ⟨χ, hχ, hχl, hχF⟩ := h K (opTranspose.symm p)
  rw [← isColimitCocone_comp_iff]
  have hc' := (isColimitCocone_iff c).2 hc
  have := hχl.comp_of_comp (χ' := opTranspose.symm (coslice.objEquiv c).val)
    (isLimitCone_iff.2 (by rwa [Equiv.apply_symm_apply])) (opTranspose.injective (by
      rw [hχ, opTranspose_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        (coslice.objEquiv c).property])) hχF
  rwa [isLimitCone_iff, opTranspose_comp, Equiv.apply_symm_apply] at this

end SSet
