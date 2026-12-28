/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Cocomparison
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryPointwise
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Basic

/-!
# The comparison map of a cocone and compact objects

Let `κ` be an uncountable regular cardinal, `S` a quasicategory with fewer than `κ` simplices, `φ` a
cocone in `S` of a shape with fewer than `κ` nondegenerate simplices, and `D` a `κ`-accessible
quasicategory with small colimits. The functor `Fun(S, D) ⟶ Fun(Δ[1], D)` which sends `F` to the
comparison map of the image of `φ` (`SSet.exists_cocomparison`) preserves `κ`-filtered colimits,
`κ`-small colimits and `κ`-compact objects (`SSet.exists_cocomparison_preserves`).
-/

public section

universe w

open CategoryTheory MonoidalClosed Limits Simplicial

namespace SSet

variable {κ : Cardinal.{w}} {K S D : SSet.{w + 1}} [Quasicategory S] [Quasicategory D]
  [HasColimitsOfSize.{w, w + 1} D] [IsCardinalAccessible D κ]

/-- **The comparison map of a cocone preserves compact objects.** Let `φ` be a `κ`-small cocone in a
quasicategory `S` with fewer than `κ` simplices, for an uncountable regular cardinal `κ`, and let
`D` be a `κ`-accessible quasicategory with small colimits. There is a functor
`Θ : Fun(S, D) ⟶ Fun(Δ[1], D)` which preserves `κ`-filtered colimits, `κ`-small colimits and
`κ`-compact objects, such that `F` sends `φ` to a colimit cocone exactly when `Θ F` is an
equivalence. -/
theorem exists_cocomparison_preserves (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : HasCardinalLT S.N κ) (hK : HasCardinalLT K.N κ) (φ : join K Δ[0] ⟶ S) :
    ∃ Θ : (ihom S).obj D ⟶ (ihom Δ[1]).obj D,
      (∀ F, Θ.app _ F ∈ (isom D).obj (Opposite.op ⦋0⦌) ↔
        IsColimitCocone (φ ≫ ihomObj₀Equiv S D F)) ∧
      PreservesCardinalFilteredColimits Θ κ ∧ PreservesCardinalSmallColimits Θ κ ∧
      ∀ F, IsCardinalCompact F κ → IsCardinalCompact (Θ.app _ F) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D κ
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D κ
  obtain ⟨Θ, h, h₁, p, c, hp, hc, h₀⟩ := exists_cocomparison (D := D) φ
    fun p ↦ HasCardinalSmallColimits.exists_isColimit κ hK p
  refine ⟨Θ, h, preservesCardinalFilteredColimits_of_forall_evalAt _ fun i ↦ ?_,
    (preservesCardinalSmallColimits_iff_forall_evalAt _).2 fun i ↦ ?_, fun F hF ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · refine h₀ ▸ ⟨fun L _ _ q r hr e he ↦ coslice.isColimit_map_of_forall_isColimit c hc e
        (fun k ↦ ?_) hr⟩
      rw [hp k]
      exact PreservesCardinalFilteredColimits.isColimit_map (κ := κ) _ he
    · exact h₁ ▸ inferInstance
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · refine h₀ ▸ ⟨fun L hL q r hr e he ↦ coslice.isColimit_map_of_forall_isColimit c hc e
        (fun k ↦ ?_) hr⟩
      rw [hp k]
      exact PreservesCardinalSmallColimits.isColimit_map κ hL _ he
    · exact h₁ ▸ inferInstance
  · have hF' := (isCardinalCompact_ihom_iff hκ hκ' hS F).1 hF
    refine (isCardinalCompact_ihom_iff hκ hκ' (hasCardinalLT_of_finite _ κ hκ.aleph0_le) _).2
      fun i ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    rw [← NatTrans.comp_app_apply]
    have he (G : ((ihom ((ihom S).obj D)).obj D) _⦋0⦌) :
        (evalAt F D).app _ G = (ihomObj₀Equiv _ D G).app _ F := by
      have h' := evalAt_app_ihomObj₀Equiv_symm F (ihomObj₀Equiv _ D G)
      rwa [Equiv.symm_apply_apply] at h'
    fin_cases i
    · have h₂ := IsCardinalCompact.of_isColimit (κ := κ) hK (fun k ↦ by
        rw [NatTrans.comp_app_apply, he, hp k]
        exact hF' _) (hc F)
      rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply, he, h₀]
        at h₂
      exact h₂
    · exact h₁ ▸ hF' _

end SSet

end
