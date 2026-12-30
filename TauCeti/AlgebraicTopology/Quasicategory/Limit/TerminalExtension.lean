/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice

/-!
# Limits of diagrams extended by a terminal object

Let `x` be an initial object of `X`. Every diagram `d : K ⟶ X` extends to a diagram `Δ[0] ⋆ K ⟶ X`
with value `x` at the cone point, and the colimits of the extension are the colimits of `d`. Dually,
the limits of a diagram can be computed after adding a terminal object. Hence a quasicategory with a
terminal object which has limits of all shapes `(Δ[0] ⋆ K)ᵒᵖ` has all limits.

## Main results

* `SSet.IsInitialVertex.exists_extension`: the extension of a diagram.
* `SSet.IsInitialVertex.isColimitCocone_map_inr_iff`: it has the same colimits.
* `SSet.IsTerminalVertex.exists_isLimitCone_comp`: limits from limits of extended diagrams.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial Opposite

namespace SSet

variable {X Y K : SSet.{u}}

/-- A diagram extends by an initial object. -/
theorem IsInitialVertex.exists_extension {x : X _⦋0⦌} (hx : X.IsInitialVertex x) (d : K ⟶ X) :
    ∃ d' : join Δ[0] K ⟶ X, join.inr _ _ ≫ d' = d ∧ join.inl _ _ ≫ d' = yonedaEquiv.symm x := by
  have := (isInitialVertex_iff_rlp_monomorphisms_π x).1 hx (Limits.initial.to K)
    (monomorphisms.infer_property _)
  have sq : CommSq (Limits.initial.to _) (Limits.initial.to K)
      (coslice.π (yonedaEquiv.symm x)) d := ⟨Limits.initial.hom_ext _ _⟩
  exact ⟨(coslice.homEquiv sq.lift).val, by rw [← coslice.comp_π, sq.fac_right],
    (coslice.homEquiv sq.lift).property⟩

/-- **Adding an initial object to a diagram does not change its colimits.** -/
theorem IsInitialVertex.isColimitCocone_map_inr_iff {φ : join (join Δ[0] K) Δ[0] ⟶ X}
    (hx : X.IsInitialVertex (yonedaEquiv (join.inl _ _ ≫ join.inl _ _ ≫ φ))) :
    IsColimitCocone (join.map (join.inr Δ[0] K) (𝟙 _) ≫ φ) ↔ IsColimitCocone φ := by
  let p : Δ[0] ⟶ X := join.inl _ _ ≫ join.inl _ _ ≫ φ
  have hp : (monomorphisms SSet.{u}).rlp (coslice.π p) := by
    have := (isInitialVertex_iff_rlp_monomorphisms_π _).1 hx
    rwa [Equiv.symm_apply_apply] at this
  let q : K ⟶ coslice p := coslice.homEquiv.symm ⟨join.inl _ _ ≫ φ, rfl⟩
  have hq : (coslice.homEquiv q).val = join.inl _ _ ≫ φ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₁ : (monomorphisms SSet.{u}).rlp (coslice.map (p := (coslice.homEquiv q).val)
      (q := q ≫ coslice.π p) (join.inr Δ[0] K) (𝟙 X) (by simp)) := by
    rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp (coslice.iteratedIso q).hom,
      coslice.iteratedIso_hom_map_inr]
    exact coslice.rlp_map_of_rlp_monomorphisms _ _ hp _
  let c : (coslice (coslice.homEquiv q).val) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, hq.symm⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h := isInitialVertex_app_iff_of_rlp_monomorphisms h₁ c
  rw [← coslice.isColimit_iff, ← coslice.isColimit_iff, ← isColimitCocone_iff,
    ← isColimitCocone_iff, coslice.objEquiv_map_app_coe, hc, Category.comp_id] at h
  exact h

/-- **Limits from limits of extended diagrams.** Let `F : X ⟶ Y` preserve a terminal object of `X`.
If all diagrams of shape `(Δ[0] ⋆ K)ᵒᵖ` in `X` have limits which `F` preserves, then so do all
diagrams of shape `Kᵒᵖ`. -/
theorem IsTerminalVertex.exists_isLimitCone_comp {x : X _⦋0⦌} (hx : X.IsTerminalVertex x)
    (F : X ⟶ Y) (hF : Y.IsTerminalVertex (F.app _ x))
    (H : ∀ d : (join Δ[0] K).op ⟶ X, ∃ χ : (join (join Δ[0] K) Δ[0]).op ⟶ X,
      opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ ∧ IsLimitCone (χ ≫ F))
    (d : K.op ⟶ X) : ∃ χ : (join K Δ[0]).op ⟶ X,
      opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ ∧ IsLimitCone (χ ≫ F) := by
  obtain ⟨d', h₁, h₂⟩ := IsInitialVertex.exists_extension ((isInitialVertex_op_iff x).2 hx)
    (opTranspose d)
  obtain ⟨χ, hχ, hχl, hχF⟩ := H (opTranspose.symm d')
  have hχd : join.inl _ _ ≫ opTranspose χ = d' := by
    rw [← opTranspose_map_comp, hχ, Equiv.apply_symm_apply]
  have hi : join.inl _ _ ≫ join.inl _ _ ≫ opTranspose χ = yonedaEquiv.symm (X.opObjEquiv.symm x) :=
    by rw [hχd, h₂]
  refine ⟨opFunctor.map (join.map (join.inr Δ[0] K) (𝟙 _)) ≫ χ, opTranspose.injective ?_, ?_, ?_⟩
  · rw [opTranspose_map_comp, opTranspose_map_comp, join.inl_map_assoc, hχd, h₁]
  · rw [isLimitCone_iff, opTranspose_map_comp, IsInitialVertex.isColimitCocone_map_inr_iff]
    · exact isLimitCone_iff.1 hχl
    · rw [hi, Equiv.apply_symm_apply]
      exact (isInitialVertex_op_iff x).2 hx
  · rw [isLimitCone_iff, Category.assoc, opTranspose_map_comp,
      IsInitialVertex.isColimitCocone_map_inr_iff]
    · exact isLimitCone_iff.1 hχF
    · rw [opTranspose_comp, ← Category.assoc, ← Category.assoc, Category.assoc (join.inl _ _), hi,
        yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (isInitialVertex_op_iff _).2 hF

end SSet
