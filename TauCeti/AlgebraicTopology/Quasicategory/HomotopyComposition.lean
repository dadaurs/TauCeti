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

* `SSet.InnerFibration.exists_homotopy_comp_of_simplex`.
* `SSet.InnerFibration.exists_homotopy_comp`, `SSet.InnerFibration.exists_homotopy_comp_right`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {X S K : SSet.{u}} (p : X ⟶ S)

/-- **Composition of natural transformations over a `2`-simplex**, with the components of the
composite. -/
theorem InnerFibration.exists_homotopy_comp_of_simplex [InnerFibration p] (τ : S _⦋2⦌)
    {f g h : K ⟶ X} (α : Homotopy f g) (β : Homotopy g h)
    (hα : α.h ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.δ 2 τ))
    (hβ : β.h ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.δ 0 τ)) :
    ∃ γ : Homotopy f h, γ.h ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.δ 1 τ) ∧
      ∀ x, Nonempty (Edge.CompStruct (α.component x) (β.component x) (γ.component x)) := by
  let q := (ihom K).map p
  have hq : InnerFibration q := inferInstance
  let a := (ihomEdgeEquiv f g).symm α
  let b := (ihomEdgeEquiv g h).symm β
  have ha : q.app _ a.edge = yonedaEquiv (curry (α.h ≫ p)) :=
    ihom_map_app_ihomEdgeEquiv_symm_edge _ _
  have hb : q.app _ b.edge = yonedaEquiv (curry (β.h ≫ p)) :=
    ihom_map_app_ihomEdgeEquiv_symm_edge _ _
  let T : ((ihom K).obj S) _⦋2⦌ := yonedaEquiv (curry (snd K Δ[2] ≫ yonedaEquiv.symm τ))
  have hT (i : Fin 3) : ((ihom K).obj S).δ i T =
      yonedaEquiv (curry (snd K Δ[1] ≫ yonedaEquiv.symm (S.δ i τ))) := by
    refine yonedaEquiv.symm.injective ?_
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← curry_natural_left, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  obtain ⟨c, σ, hσ⟩ := InnerFibration.exists_compStruct q T a b
    ((hT 2).trans (by rw [ha, hα])) ((hT 0).trans (by rw [hb, hβ]))
  have hc : q.app _ c.edge = yonedaEquiv (curry (snd K Δ[1] ≫ yonedaEquiv.symm (S.δ 1 τ))) := by
    rw [← σ.d₁, δ_naturality_apply, hσ, hT]
  obtain ⟨γ, rfl⟩ := (ihomEdgeEquiv f h).symm.surjective c
  refine ⟨γ, ?_, fun x ↦ ?_⟩
  · rw [ihom_map_app_ihomEdgeEquiv_symm_edge] at hc
    exact curry_injective (yonedaEquiv.injective hc)
  · rw [Homotopy.component_eq_ofEq_map_evalAt, Homotopy.component_eq_ofEq_map_evalAt,
      Homotopy.component_eq_ofEq_map_evalAt]
    exact ⟨.mk (σ.map (evalAt x X)).simplex
      ((σ.map (evalAt x X)).d₂.trans (Edge.ofEq_edge _ _ _).symm)
      ((σ.map (evalAt x X)).d₀.trans (Edge.ofEq_edge _ _ _).symm)
      ((σ.map (evalAt x X)).d₁.trans (Edge.ofEq_edge _ _ _).symm)⟩

/-- Composition of natural transformations over an edge, with the components of the composite. The
first transformation lies in the fibre over the source of the edge. -/
theorem InnerFibration.exists_homotopy_comp [InnerFibration p] {s t : S _⦋0⦌} (e : Edge s t)
    {f g h : K ⟶ X} (α : Homotopy f g) (β : Homotopy g h) (hα : α.h ≫ p = const s)
    (hβ : β.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    ∃ γ : Homotopy f h, γ.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      ∀ x, Nonempty (Edge.CompStruct (α.component x) (β.component x) (γ.component x)) := by
  have h₀ : S.δ 0 (S.σ 0 e.edge) = e.edge := δ_comp_σ_self_apply (0 : Fin 2) _
  have h₁ : S.δ 1 (S.σ 0 e.edge) = e.edge := δ_comp_σ_succ_apply (0 : Fin 2) _
  have h₂ : S.δ 2 (S.σ 0 e.edge) = S.σ 0 s :=
    (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans
      (congrArg (S.σ 0) e.src_eq)
  have h := InnerFibration.exists_homotopy_comp_of_simplex p (S.σ 0 e.edge) α β
    (by rw [hα, h₂, σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply, comp_const])
    (by rw [hβ, h₀])
  rwa [h₁] at h

/-- Composition of natural transformations over an edge, with the components of the composite. The
second transformation lies in the fibre over the target of the edge. -/
theorem InnerFibration.exists_homotopy_comp_right [InnerFibration p] {s t : S _⦋0⦌} (e : Edge s t)
    {f g h : K ⟶ X} (α : Homotopy f g) (β : Homotopy g h)
    (hα : α.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge) (hβ : β.h ≫ p = const t) :
    ∃ γ : Homotopy f h, γ.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      ∀ x, Nonempty (Edge.CompStruct (α.component x) (β.component x) (γ.component x)) := by
  have h₀ : S.δ 0 (S.σ 1 e.edge) = S.σ 0 t :=
    (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans
      (congrArg (S.σ 0) e.tgt_eq)
  have h₁ : S.δ 1 (S.σ 1 e.edge) = e.edge := δ_comp_σ_self_apply (1 : Fin 2) _
  have h₂ : S.δ 2 (S.σ 1 e.edge) = e.edge := δ_comp_σ_succ_apply (1 : Fin 2) _
  have h := InnerFibration.exists_homotopy_comp_of_simplex p (S.σ 1 e.edge) α β (by rw [hα, h₂])
    (by rw [hβ, h₀, σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply, comp_const])
  rwa [h₁] at h

end SSet

end
