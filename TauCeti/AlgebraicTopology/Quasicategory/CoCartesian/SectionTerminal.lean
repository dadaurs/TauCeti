/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.RelativeTerminalVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyTerminal

/-!
# Lifts with relatively terminal values are terminal

Let `q : X ⟶ Z` be a map of simplicial sets and `p : K ⟶ Z`. A lift `K ⟶ X` of `p` all of whose
values are terminal over `Z` is a terminal object of the simplicial set of lifts of `p`.

## Main results

* `SSet.ihomOver.isTerminalVertex_of_forall`: the statement.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.9 and §4.3.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {K X Z : SSet.{u}}

/-- **Lifts with relatively terminal values are terminal** among all lifts. -/
theorem ihomOver.isTerminalVertex_of_forall {q : X ⟶ Z} {p : K ⟶ Z}
    {G : (ihomOver q p : SSet) _⦋0⦌}
    (hG : ∀ k, IsTerminalVertexOver q ((obj₀Equiv G).val.app _ k)) :
    (ihomOver q p : SSet).IsTerminalVertex G := by
  let f : K ⊗ Δ[0] ⟶ Z := fst _ _ ≫ p
  let e : (ihomOver q p : SSet) ⟶ ihomFamily q f :=
    ihomFamily.lift (stdSimplex.isTerminalObj₀.from _) (homEquiv (𝟙 _)).val (by
      rw [(homEquiv _).property, whiskerLeft_fst_assoc])
  let r : ihomFamily q f ⟶ ihomOver q p :=
    homEquiv.symm ⟨ihomFamily.ev q f, by rw [ihomFamily.ev_comp, whiskerLeft_fst_assoc]⟩
  have her : e ≫ r = 𝟙 _ := homEquiv.injective (Subtype.ext (by
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ihomFamily.whiskerLeft_lift_ev]))
  have h := ihomFamily.isTerminalVertexOver_of_forall_evalAt (G := e.app _ G) fun k ↦ by
    have h₁ : e ≫ ihomFamily.evalAt q f k = lift (const k) (𝟙 _) ≫ (homEquiv (𝟙 _)).val := by
      rw [ihomFamily.evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id,
        ← ihomFamily.whiskerLeft_lift_ev (stdSimplex.isTerminalObj₀.from _) (homEquiv (𝟙 _)).val,
        lift_whiskerLeft_assoc, Category.id_comp]
    have h₂ := obj₀Equiv_app_coe (𝟙 (ihomOver q p : SSet)) G
    rw [NatTrans.id_app, ConcreteCategory.id_apply] at h₂
    rw [← NatTrans.comp_app_apply, h₁]
    have h₃ := hG k
    rw [h₂] at h₃
    have h₄ : (lift (const k) (𝟙 (ihomOver q p : SSet))).app (op ⦋0⦌) G =
        (lift (𝟙 K) (const G)).app (op ⦋0⦌) k :=
      by
      have hc {Y W : SSet.{u}} (y : Y _⦋0⦌) (w : W _⦋0⦌) : (const y : W ⟶ Y).app _ w = y := by
        have h := congrArg (fun φ ↦ yonedaEquiv φ) (comp_const (yonedaEquiv.symm w) y)
        rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const] at h
      exact Prod.ext (hc k G) (hc G k).symm
    rwa [NatTrans.comp_app_apply, h₄, ← NatTrans.comp_app_apply]
  refine .of_retract e r her ((isTerminalVertex_iff_last_vertex _).2 fun n t ht ↦ ?_)
  obtain ⟨l, hl, -⟩ := (isTerminalVertexOver_iff _ _).1 h t (stdSimplex.isTerminalObj₀.from _) ht
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨l, hl.symm⟩

end SSet

end
