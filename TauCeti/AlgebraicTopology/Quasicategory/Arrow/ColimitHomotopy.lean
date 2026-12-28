/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Comparison

/-!
# Homotopies between colimit cocones

A homotopy between two colimit cocones is a natural transformation of diagrams together with the
induced map of colimits. If the components at the vertices of the diagram are equivalences, then so
is the component at the cone point.

## Main results

* `SSet.isEquivalence_component_of_isColimitCocone`
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace SSet

variable {K D : SSet.{u}} [Quasicategory D] {φ ψ : join K Δ[0] ⟶ D}

/-- **Colimits of equivalences are equivalences**, for homotopies between colimit cocones. -/
theorem isEquivalence_component_of_isColimitCocone (h : Homotopy φ ψ) (hφ : IsColimitCocone φ)
    (hψ : IsColimitCocone ψ)
    (hK : ∀ k, (h.component ((join.inl K Δ[0]).app _ k)).IsEquivalence) (v : Δ[0] _⦋0⦌) :
    (h.component ((join.inr K Δ[0]).app _ v)).IsEquivalence := by
  let Θ : join K Δ[0] ⟶ (ihom Δ[1]).obj D := curry (lift (snd _ _) (fst _ _) ≫ h.h)
  have hΘ (x : (join K Δ[0]) _⦋0⦌) :
      Θ.app _ x ∈ (isom D).obj (op ⦋0⦌) ↔ (h.component x).IsEquivalence := by
    rw [mem_isom_obj_zero_iff]
    refine Edge.isEquivalence_iff_of_edge_eq ?_
    have h' : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
      ext i
      fin_cases i <;> rfl
    rw [Edge.mk'_edge, Homotopy.component_edge, h', ihomObj₀Equiv_app, uncurry_curry,
      comp_lift_assoc, lift_snd, lift_fst, ← yonedaEquiv_comp, Category.id_comp]
  have h₀ : Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) D = φ := by
    rw [curry_evalAt, comp_lift_assoc, lift_snd, lift_fst]
    exact h.h₀
  have h₁ : Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) D = ψ := by
    rw [curry_evalAt, comp_lift_assoc, lift_snd, lift_fst]
    exact h.h₁
  let c : (coslice (join.inl _ _ ≫ Θ)) _⦋0⦌ := coslice.objEquiv.symm ⟨Θ, rfl⟩
  have hc₀ : (coslice.objEquiv c).val = Θ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hc := mem_isom_of_forall_isColimit c (fun i ↦ ?_) fun k ↦ (hΘ _).2 (hK k)
  · refine (hΘ _).1 ?_
    rw [coslice.π_app, hc₀] at hc
    have : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      stdSimplex.obj₀Equiv.subsingleton
    obtain rfl : yonedaEquiv (𝟙 Δ[0]) = v := Subsingleton.elim _ _
    exact hc
  · rw [← isColimitCocone_comp_iff, hc₀]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    exacts [h₀.symm ▸ hφ, h₁.symm ▸ hψ]

end SSet
