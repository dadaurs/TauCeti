/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.ConeInclusion

/-!
# Colimits in left fibrations

Let `p : X ⟶ S` be a left fibration and `K` a weakly contractible simplicial set. Then `p` creates
colimits of shape `K`: if the image in `S` of a diagram `f : K ⟶ X` has a colimit, then the colimit
cocone lifts to a colimit cocone of `f`. For instance, the forgetful functor `S_{a/} ⟶ S` of
an undercategory creates geometric realizations.

It follows that left fibrations satisfy the Barr–Beck condition. This applies to a left fibration
which has a left adjoint, such as the forgetful functor of an undercategory in the presence of
coproducts.

## Main results

* `SSet.IsColimitCocone.exists_lift_of_leftFibration`: left fibrations create colimits.
* `SSet.IsColimitCocone.comp_leftFibration`: they preserve the colimits which exist in the base.
* `SSet.isBarrBeck_of_leftFibration`: left fibrations satisfy the Barr–Beck condition.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 1.2.13.8 and 4.4.2.9.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial Opposite

namespace SSet

variable {K X S : SSet.{u}}

/-- **Left fibrations create colimits** of weakly contractible shapes. -/
theorem IsColimitCocone.exists_lift_of_leftFibration (p : X ⟶ S) [LeftFibration p]
    [IsWeaklyContractible K] {f : K ⟶ X} {ψ : join K Δ[0] ⟶ S} (hψ : IsColimitCocone ψ)
    (h : join.inl K Δ[0] ≫ ψ = f ≫ p) :
    ∃ φ : join K Δ[0] ⟶ X, join.inl K Δ[0] ≫ φ = f ∧ φ ≫ p = ψ ∧ IsColimitCocone φ := by
  have hl := join.leftAnodyneExtensions_inl_of_isWeaklyContractible K
  have := hl.hasLiftingProperty p
  have sq : CommSq f (join.inl K Δ[0]) p ψ := ⟨h.symm⟩
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_⟩
  have hφ : IsColimitCocone (sq.lift ≫ p) := by rwa [sq.fac_right]
  rw [isColimitCocone_iff_rlp] at hφ ⊢
  rw [← coslice.restrictionMap_fst (join.inl K Δ[0]) p sq.lift]
  exact MorphismProperty.comp_mem _ _ _
    (coslice.rlp_restrictionMap_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ hl) p sq.lift)
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _).flip hφ)

/-- A left fibration preserves a colimit of weakly contractible shape if the image of the diagram
has a colimit. -/
theorem IsColimitCocone.comp_leftFibration [S.Quasicategory] (p : X ⟶ S) [LeftFibration p]
    [IsWeaklyContractible K] {φ : join K Δ[0] ⟶ X} (hφ : IsColimitCocone φ)
    (h : ∃ ψ : join K Δ[0] ⟶ S, join.inl _ _ ≫ ψ = (join.inl _ _ ≫ φ) ≫ p ∧ IsColimitCocone ψ) :
    IsColimitCocone (φ ≫ p) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨ψ, hψ, hψ'⟩ := h
  obtain ⟨φ', h, h', hφ'⟩ := hψ'.exists_lift_of_leftFibration p hψ
  exact hφ'.comp_of_comp hφ h (h' ▸ hψ')

/-- **Left fibrations satisfy the Barr–Beck condition.** -/
theorem isBarrBeck_of_leftFibration [S.Quasicategory] (p : X ⟶ S) [LeftFibration p] :
    IsBarrBeck p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  refine ⟨fun _ _ e he ↦ (Edge.isEquivalence_map_iff_of_leftFibration p e).1 he, fun f hf ↦ ?_,
    fun φ hp hφ ↦ ?_⟩
  · obtain ⟨ψ, hψ, hψ'⟩ := hf.exists_isColimitCocone
    obtain ⟨φ, h, -, hφ⟩ := hψ'.exists_lift_of_leftFibration p hψ
    exact ⟨φ, h, hφ⟩
  · obtain ⟨ψ, hψ, hψ'⟩ := hp.exists_isColimitCocone
    obtain ⟨φ', h, h', hφ'⟩ := hψ'.exists_lift_of_leftFibration p hψ
    exact hφ'.comp_of_comp hφ h (h' ▸ hψ')

end SSet
