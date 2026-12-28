/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise

/-!
# The comparison map of a cocone

Let `φ : K ⋆ Δ[0] ⟶ S` be a cocone with vertex `s` in a simplicial set `S`, and `D` a quasicategory
with colimits of shape `K`. A functor `F : S ⟶ D` sends `φ` to a cocone in `D`, with a comparison
map `colim_k F(φ k) ⟶ F s`. These maps form a functor `Θ : Fun(S, D) ⟶ Fun(Δ[1], D)`, and `F`
sends `φ` to a colimit cocone exactly when `Θ F` is an equivalence
(`SSet.exists_cocomparison`).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {K S D : SSet.{u}}

/-- **The comparison map of a cocone.** Let `φ` be a cocone of shape `K` in `S` and `D` a
quasicategory with colimits of shape `K`. There is a functor `Θ : Fun(S, D) ⟶ Fun(Δ[1], D)` with the
following properties. A functor `F` sends `φ` to a colimit cocone exactly when `Θ F` is an
equivalence, the target of `Θ F` is the value of `F` at the vertex of `φ`, and the source of `Θ F`
is the colimit of the values of `F` at `φ k`, naturally in `F`. -/
theorem exists_cocomparison [Quasicategory D] (φ : join K Δ[0] ⟶ S)
    (hK : ∀ p : K ⟶ D, ∃ c, coslice.IsColimit p c) :
    ∃ Θ : (ihom S).obj D ⟶ (ihom Δ[1]).obj D,
      (∀ F, Θ.app _ F ∈ (isom D).obj (Opposite.op ⦋0⦌) ↔
        IsColimitCocone (φ ≫ ihomObj₀Equiv S D F)) ∧
      Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) D =
        evalAt (φ.app _ ((join.inr K Δ[0]).app _ (yonedaEquiv (𝟙 _)))) D ∧
      ∃ (p : K ⟶ (ihom ((ihom S).obj D)).obj D) (c : (coslice p) _⦋0⦌),
        (∀ k, ihomObj₀Equiv _ D (p.app _ k) =
          evalAt (φ.app _ ((join.inl K Δ[0]).app _ k)) D) ∧
        (∀ F, coslice.IsColimit (p ≫ evalAt F D)
          ((coslice.map (𝟙 K) (evalAt F D) (Category.id_comp _)).app _ c)) ∧
        ihomObj₀Equiv _ D ((coslice.π p).app _ c) =
          Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) D := by
  -- The evaluation functors, as a diagram of shape `S`.
  let ev : S ⟶ (ihom ((ihom S).obj D)).obj D := ihomSwapEquiv _ _ _ (𝟙 _)
  have hev (s : S _⦋0⦌) : ihomObj₀Equiv _ D (ev.app _ s) = evalAt s D := by
    rw [ihomObj₀Equiv_ihomSwapEquiv_app, Category.id_comp]
  have hev' (F : ((ihom S).obj D) _⦋0⦌) : ev ≫ evalAt F D = ihomObj₀Equiv S D F := by
    rw [ihomSwapEquiv_evalAt, NatTrans.id_app, types_id_apply]
  let p := join.inl K Δ[0] ≫ φ ≫ ev
  obtain ⟨c, hc⟩ := coslice.exists_forall_isColimit_evalAt (p := p) (fun F ↦ hK _)
  let c' : (coslice p) _⦋0⦌ := coslice.objEquiv.symm ⟨φ ≫ ev, rfl⟩
  obtain ⟨e⟩ := (coslice.isColimit_of_forall_evalAt c hc).nonempty_edge c'
  let a := e.map (coslice.π p)
  have hc' : (coslice.π p).app _ c' =
      ev.app _ (φ.app _ ((join.inr K Δ[0]).app _ (yonedaEquiv (𝟙 _)))) := by
    rw [← coslice.objEquiv_coe_app_inr, Equiv.apply_symm_apply]
    rfl
  let Θ := ihomSwapEquiv _ _ _ (yonedaEquiv.symm a.edge)
  refine ⟨Θ, fun F ↦ ?_, ?_, p, c, fun k ↦ ?_, hc, ?_⟩
  · have h₀ : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
      ext i
      fin_cases i <;> rfl
    let P := coslice.map (q := p ≫ evalAt F D) (𝟙 K) (evalAt F D) (Category.id_comp _)
    have h₁ : IsColimitCocone (φ ≫ ihomObj₀Equiv S D F) ↔
        coslice.IsColimit (p ≫ evalAt F D) (P.app _ c') := by
      rw [← isColimitCocone_iff, coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id,
        Category.id_comp, Category.assoc, hev']
    rw [h₁, (hc F).isColimit_iff_isEquivalence_map_π (e.map P), mem_isom_obj_zero_iff]
    refine Edge.isEquivalence_iff_of_edge_eq ?_
    rw [Edge.mk'_edge, ihomObj₀Equiv_ihomSwapEquiv_app, h₀, ← yonedaEquiv_comp, Category.id_comp,
      yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (coslice.map_π (𝟙 K) (evalAt F D)
      (Category.id_comp _)) _) e.edge).symm
  · rw [ihomSwapEquiv_evalAt, a.yonedaEquiv_symm_edge_app_one, hc', hev]
  · rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hev]
  · rw [ihomSwapEquiv_evalAt, a.yonedaEquiv_symm_edge_app_zero]

end SSet

end
