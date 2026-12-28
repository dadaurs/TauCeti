/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Composition of natural transformations over an edge

Let `p : X ⟶ S` be an inner fibration and `e` an edge of `S` with source `s`. A natural
transformation in the fibre over `s` can be composed with a natural transformation over `e`, and
the composite again lies over `e`.

## Main results

* `SSet.InnerFibration.exists_homotopy_comp`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {X S K : SSet.{u}} (p : X ⟶ S)

/-- Composition of natural transformations over an edge, with the components of the composite. -/
theorem InnerFibration.exists_homotopy_comp [InnerFibration p] {s t : S _⦋0⦌} (e : Edge s t)
    {f g h : K ⟶ X} (α : Homotopy f g) (β : Homotopy g h) (hα : α.h ≫ p = const s)
    (hβ : β.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    ∃ γ : Homotopy f h, γ.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      ∀ x, Nonempty (Edge.CompStruct (α.component x) (β.component x) (γ.component x)) := by
  let q := (ihom K).map p
  have hq : InnerFibration q := inferInstance
  let a := (ihomEdgeEquiv f g).symm α
  let b := (ihomEdgeEquiv g h).symm β
  have ha : q.app _ a.edge = yonedaEquiv (curry (α.h ≫ p)) :=
    ihom_map_app_ihomEdgeEquiv_symm_edge _ _
  have hb : q.app _ b.edge = yonedaEquiv (curry (β.h ≫ p)) :=
    ihom_map_app_ihomEdgeEquiv_symm_edge _ _
  have hg : g ≫ p = const s := by
    rw [← α.h₁, Category.assoc, hα, comp_const]
  have hg' : q.app _ ((ihomObj₀Equiv K X).symm g) = (ihomObj₀Equiv K S).symm (const s) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, hg]
  have h₂ : ((ihom K).obj S).δ 2 (((ihom K).obj S).σ 0 (q.app _ b.edge)) = q.app _ a.edge := by
    refine (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans ?_
    rw [← δ_naturality_apply, b.src_eq, hg', σ_zero_ihomObj₀Equiv_symm, ha, hα, comp_const]
  obtain ⟨c, σ, hσ⟩ := InnerFibration.exists_compStruct q
    (((ihom K).obj S).σ 0 (q.app _ b.edge)) a b h₂ (δ_comp_σ_self_apply (0 : Fin 2) _)
  have hc : q.app _ c.edge = q.app _ b.edge := by
    rw [← σ.d₁, δ_naturality_apply, hσ]
    exact δ_comp_σ_succ_apply (0 : Fin 2) _
  obtain ⟨γ, rfl⟩ := (ihomEdgeEquiv f h).symm.surjective c
  refine ⟨γ, ?_, fun x ↦ ?_⟩
  · rw [hb, ihom_map_app_ihomEdgeEquiv_symm_edge] at hc
    exact (curry_injective (yonedaEquiv.injective hc)).trans hβ
  · rw [Homotopy.component_eq_ofEq_map_evalAt, Homotopy.component_eq_ofEq_map_evalAt,
      Homotopy.component_eq_ofEq_map_evalAt]
    exact ⟨.mk (σ.map (evalAt x X)).simplex
      ((σ.map (evalAt x X)).d₂.trans (Edge.ofEq_edge _ _ _).symm)
      ((σ.map (evalAt x X)).d₀.trans (Edge.ofEq_edge _ _ _).symm)
      ((σ.map (evalAt x X)).d₁.trans (Edge.ofEq_edge _ _ _).symm)⟩

end SSet

end
