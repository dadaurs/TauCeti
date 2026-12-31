/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg

/-!
# Edges of slices

An edge out of a vertex `u : y ⟶ x` of the slice `C_{/x}` is a triangle in `C`: a factorization
`y ⟶ z ⟶ x` of `u` gives an edge from `u` to a vertex over `z`
(`SSet.slice.exists_edge_of_compStruct`).
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.slice

variable {C : SSet.{u}} {x : C _⦋0⦌}

/-- A factorization of a vertex `u : y ⟶ x` of `C_{/x}` through `z` gives an edge of `C_{/x}` from
`u` to the vertex `z ⟶ x`. -/
theorem exists_edge_of_compStruct (u : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌) {z : C _⦋0⦌}
    (e : Edge ((slice.π _).app _ u) z) {x' : C _⦋0⦌} (f : Edge z x')
    {g : Edge ((slice.π _).app _ u) x'} (h : Edge.CompStruct e f g)
    (hg : g.edge = (leg u (yonedaEquiv (𝟙 Δ[0]))).edge) :
    ∃ q, (slice.π (const x : Δ[0] ⟶ C)).app _ q = z ∧
      (leg q (yonedaEquiv (𝟙 Δ[0]))).edge = f.edge ∧ Nonempty (Edge u q) := by
  let σ : join Δ[1] Δ[0] ⟶ C := (join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm h.simplex
  have h₀ : join.inl _ _ ≫ σ = yonedaEquiv.symm e.edge := by
    have h' := join.δ_last_comp_stdSimplexIso_inv.{u} 1
    rw [Iso.comp_inv_eq] at h'
    rw [← Category.assoc, ← h', stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ h.d₂
  have h₁ : join.map (stdSimplex.δ 1) (𝟙 _) ≫ σ = (objEquiv u).val := by
    have h' := join.δ_castSucc_comp_stdSimplexIso_inv.{u} (n := 0) 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h'
    have h₃ := map_id_comp_objEquiv u (yonedaEquiv (𝟙 Δ[0]))
    rw [Equiv.symm_apply_apply, join.map_id, Category.id_comp, ← hg] at h₃
    rw [h₃]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h'.symm).trans ?_)
    rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg (fun y ↦ _ ≫ yonedaEquiv.symm y) h.d₁
  have h₂ : join.inr _ _ ≫ σ = const x := by
    rw [← (objEquiv u).property, ← h₁, join.inr_map_assoc, Category.id_comp]
  have h₄ : join.map (stdSimplex.δ 0) (𝟙 _) ≫ σ =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge := by
    have h' := join.δ_castSucc_comp_stdSimplexIso_inv.{u} (n := 0) 0
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h'
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h'.symm).trans ?_)
    rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg (fun y ↦ _ ≫ yonedaEquiv.symm y) h.d₀
  let F : Δ[1] ⟶ slice (const x : Δ[0] ⟶ C) := homEquiv.symm ⟨σ, h₂⟩
  refine ⟨yonedaEquiv (stdSimplex.δ 0 ≫ F), ?_, ?_, ⟨Edge.mk (yonedaEquiv F) ?_ ?_⟩⟩
  · rw [← yonedaEquiv_comp, Category.assoc, comp_π, Equiv.apply_symm_apply, h₀,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, Equiv.apply_symm_apply]
  · rw [leg_edge, Equiv.symm_apply_apply, join.map_id, Category.id_comp, objEquiv_apply,
      Equiv.symm_apply_apply, homEquiv_comp_coe, Equiv.apply_symm_apply, h₄,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine objEquiv.injective (Subtype.ext ?_)
    rw [← h₁, objEquiv_apply, Equiv.symm_apply_apply, homEquiv_comp_coe, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]

end SSet.slice

end
