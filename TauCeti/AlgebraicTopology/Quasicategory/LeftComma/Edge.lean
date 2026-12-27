/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma

/-!
# Vertices and edges of the comma simplicial sets of arrows into a vertex

Let `i : A ⟶ B` be a map of simplicial sets and `b` a vertex of `B`. A vertex `v` of the comma
simplicial set `A ×_B B_{/b}` over a vertex `a` of `A` is the same as an edge `i a ⟶ b` of `B`,
which we call the leg of `v` (`SSet.leftComma.leg`, `SSet.leftComma.exists_leg_edge_eq`). There is
an edge from `v` to `w` over an edge `f` of `A` exactly when the leg of `v` is the composite of
`i f` and the leg of `w`. This is the dual of `TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.leftComma

variable {A B : SSet.{u}} {i : A ⟶ B} {b : B _⦋0⦌}

/-- The edge to `b` underlying a vertex of the comma simplicial set `A ×_B B_{/b}`. -/
noncomputable def leg (v : (leftComma i b) _⦋0⦌) : B.Edge (i.app _ ((π i b).app _ v)) b :=
  Edge.mk (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (yonedaEquiv.symm v) (𝟙 _) ≫
      coconeMap i b))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
      join.inl_map_assoc, inl_coconeMap, yonedaEquiv_comp, Equiv.apply_symm_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
      join.inr_map_assoc, Category.id_comp, inr_coconeMap, yonedaEquiv_const])

/-- The simplex underlying `SSet.leftComma.leg`. -/
lemma leg_edge (v : (leftComma i b) _⦋0⦌) : (leg v).edge =
    yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (yonedaEquiv.symm v) (𝟙 _) ≫
      coconeMap i b) :=
  (rfl)

/-- The leg of a vertex of the comma simplicial set is the leg of the corresponding vertex of the
slice. -/
lemma leg_toSlice_edge (v : (leftComma i b) _⦋0⦌) (k : Δ[0] _⦋0⦌) :
    (slice.leg ((toSlice i b).app _ v) k).edge = (leg v).edge := by
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [slice.leg_edge, leg_edge, slice.objEquiv_app_coe, homEquiv_toSlice, hk, join.map_id,
    Category.id_comp]

/-- The tautological cocone restricted to a vertex is given by the leg of this vertex. -/
lemma map_id_comp_coconeMap (v : (leftComma i b) _⦋0⦌) :
    join.map (yonedaEquiv.symm v) (𝟙 _) ≫ coconeMap i b =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (leg v).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- Every edge from `i a` to `b` is the leg of a vertex over `a`. -/
lemma exists_leg_edge_eq (a : A _⦋0⦌) (e : B.Edge (i.app _ a) b) :
    ∃ v : (leftComma i b) _⦋0⦌, (π i b).app _ v = a ∧ (leg v).edge = e.edge := by
  let F : Δ[0] ⟶ leftComma i b := lift (const a)
    ((join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.edge)
    (by
      rw [join.inr_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        e.tgt_eq, yonedaEquiv_symm_zero])
    (by
      rw [join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        e.src_eq, yonedaEquiv_symm_zero, const_comp])
  refine ⟨yonedaEquiv F, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, lift_π, yonedaEquiv_const]
  · rw [leg_edge, Equiv.symm_apply_apply, map_lift_coconeMap, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]

/-- An edge of the comma simplicial set gives a commutative triangle of legs. -/
noncomputable def legCompStruct {v w : (leftComma i b) _⦋0⦌} (e : (leftComma i b).Edge v w) :
    Edge.CompStruct ((e.map (π i b)).map i) (leg w) (leg v) :=
  have key (j : Fin 2) : B.δ j.castSucc (yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (yonedaEquiv.symm e.edge) (𝟙 _) ≫ coconeMap i b)) =
      (leg ((leftComma i b).δ j e.edge)).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_castSucc_comp_stdSimplexIso_inv_assoc, leg_edge,
      ← join.map_comp_assoc, Category.id_comp, stdSimplex.δ_comp_yonedaEquiv_symm]
  Edge.CompStruct.mk (yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (yonedaEquiv.symm e.edge) (𝟙 _) ≫ coconeMap i b))
    (by
      have := join.δ_last_comp_stdSimplexIso_inv.{u} 1
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      erw [reassoc_of% this]
      rw [join.inl_map_assoc, inl_coconeMap, yonedaEquiv_comp, Equiv.apply_symm_apply,
        Edge.map_edge, Edge.map_edge, NatTrans.comp_app, ConcreteCategory.comp_apply])
    ((key 0).trans (by rw [e.tgt_eq]))
    ((key 1).trans (by rw [e.src_eq]))

/-- A commutative triangle of legs gives an edge of the comma simplicial set. -/
lemma exists_edge_of_compStruct {v w : (leftComma i b) _⦋0⦌}
    (f : A.Edge ((π i b).app _ v) ((π i b).app _ w))
    (h : Edge.CompStruct (f.map i) (leg w) (leg v)) :
    ∃ e : (leftComma i b).Edge v w, (e.map (π i b)).edge = f.edge := by
  let σ := yonedaEquiv.symm h.simplex
  have hσ (j : Fin 2) (x : (leftComma i b) _⦋0⦌) (hx : B.δ j.castSucc h.simplex = (leg x).edge) :
      join.map (stdSimplex.δ j) (𝟙 _) ≫ (join.stdSimplexIso 1 0).hom ≫ σ =
        join.map (yonedaEquiv.symm x) (𝟙 _) ≫ coconeMap i b := by
    rw [map_id_comp_coconeMap, ← hx, ← stdSimplex.δ_comp_yonedaEquiv_symm, ← Iso.inv_comp_eq,
      ← join.δ_castSucc_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc]
  have h₀ : join.inr _ _ ≫ (join.stdSimplexIso 1 0).hom ≫ σ = const b := by
    have := congrArg (join.inr _ _ ≫ ·) (hσ 1 v h.d₁)
    simpa only [join.inr_map_assoc, Category.id_comp, inr_coconeMap] using this
  have h₁ : join.inl _ _ ≫ (join.stdSimplexIso 1 0).hom ≫ σ = yonedaEquiv.symm f.edge ≫ i := by
    rw [show join.inl Δ[1] Δ[0] = stdSimplex.δ 2 ≫ (join.stdSimplexIso.{u} 1 0).inv from
      (join.δ_last_comp_stdSimplexIso_inv 1).symm, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, h.d₂, yonedaEquiv_symm_comp, Edge.map_edge]
  let F : Δ[1] ⟶ leftComma i b := lift (yonedaEquiv.symm f.edge) _ h₀ h₁
  have key (j : Fin 2) (x : (leftComma i b) _⦋0⦌) (hx : A.δ j f.edge = (π i b).app _ x)
      (hx' : B.δ j.castSucc h.simplex = (leg x).edge) :
      (leftComma i b).δ j (yonedaEquiv F) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
    apply hom_ext
    · rw [Category.assoc, lift_π, stdSimplex.δ_comp_yonedaEquiv_symm, hx, yonedaEquiv_symm_comp]
    · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc, map_lift_coconeMap, Category.id_comp,
        hσ j x hx']
  refine ⟨Edge.mk (yonedaEquiv F) (key 1 v f.src_eq h.d₁) (key 0 w f.tgt_eq h.d₀), ?_⟩
  rw [Edge.map_edge]
  change (π i b).app _ (yonedaEquiv F) = _
  rw [← yonedaEquiv_comp, lift_π, Equiv.apply_symm_apply]

end SSet.leftComma
