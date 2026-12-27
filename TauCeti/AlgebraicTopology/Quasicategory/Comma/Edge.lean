/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma

/-!
# Vertices and edges of comma simplicial sets

Let `i : A ⟶ B` be a map of simplicial sets and `b` a vertex of `B`. A vertex `v` of the comma
simplicial set `A ×_B B_{b/}` over a vertex `a` of `A` is the same as an edge `b ⟶ i a` of `B`,
which we call the leg of `v` (`SSet.comma.leg`, `SSet.comma.exists_leg_edge_eq`). When `B` is a
quasicategory, there is an edge from `v` to `w` over an edge `f` of `A` exactly when the leg of `w`
is the composite of the leg of `v` and `i f` in the homotopy category
(`SSet.comma.nonempty_edge_iff`).

Hence a cocone under `i` with apex `y` gives a map from the connected components of `A ×_B B_{b/}`
to the homotopy classes of edges from `b` to `y`, by composition with the legs of the cocone
(`SSet.comma.homMk_leg_comp_homMk_leg_eq`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and §4.1.3.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

open HomotopyCategory

/-- Whether the classes of two edges compose to the class of a third depends only on the
underlying simplices of the three edges. -/
lemma HomotopyCategory.homMk_comp_homMk_eq_of_edge_eq {X : SSet.{u}} {x y z x' y' z' : X _⦋0⦌}
    {e : X.Edge x y} {f : X.Edge y z} {g : X.Edge x z} {e' : X.Edge x' y'} {f' : X.Edge y' z'}
    {g' : X.Edge x' z'} (he : e.edge = e'.edge) (hf : f.edge = f'.edge) (hg : g.edge = g'.edge)
    (h : homMk e ≫ homMk f = homMk g) : homMk e' ≫ homMk f' = homMk g' := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, he]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, he]
  obtain rfl : z = z' := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  obtain rfl : e = e' := Edge.ext he
  obtain rfl : f = f' := Edge.ext hf
  obtain rfl : g = g' := Edge.ext hg
  exact h

/-- Whether two composites of classes of edges agree depends only on the underlying simplices of the
edges, when the source and the target are fixed. -/
lemma HomotopyCategory.homMk_comp_homMk_eq_comp_of_edge_eq {X : SSet.{u}}
    {x y₁ y₂ y₁' y₂' z : X _⦋0⦌} {e₁ : X.Edge x y₁} {f₁ : X.Edge y₁ z} {e₂ : X.Edge x y₂}
    {f₂ : X.Edge y₂ z} {e₁' : X.Edge x y₁'} {f₁' : X.Edge y₁' z} {e₂' : X.Edge x y₂'}
    {f₂' : X.Edge y₂' z} (he₁ : e₁.edge = e₁'.edge) (hf₁ : f₁.edge = f₁'.edge)
    (he₂ : e₂.edge = e₂'.edge) (hf₂ : f₂.edge = f₂'.edge)
    (h : homMk e₁ ≫ homMk f₁ = homMk e₂ ≫ homMk f₂) :
    homMk e₁' ≫ homMk f₁' = homMk e₂' ≫ homMk f₂' := by
  obtain rfl : y₁ = y₁' := by rw [← e₁.tgt_eq, ← e₁'.tgt_eq, he₁]
  obtain rfl : y₂ = y₂' := by rw [← e₂.tgt_eq, ← e₂'.tgt_eq, he₂]
  obtain rfl : e₁ = e₁' := Edge.ext he₁
  obtain rfl : f₁ = f₁' := Edge.ext hf₁
  obtain rfl : e₂ = e₂' := Edge.ext he₂
  obtain rfl : f₂ = f₂' := Edge.ext hf₂
  exact h

namespace comma

variable {A B : SSet.{u}} {i : A ⟶ B} {b : B _⦋0⦌}

/-- The edge from `b` underlying a vertex of the comma simplicial set `A ×_B B_{b/}`. -/
noncomputable def leg (v : (comma i b) _⦋0⦌) : B.Edge b (i.app _ ((π i b).app _ v)) :=
  Edge.mk (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 _) (yonedaEquiv.symm v) ≫
      coneMap i b))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
      join.inl_map_assoc, Category.id_comp, inl_coneMap, yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
      join.inr_map_assoc, inr_coneMap, yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app,
      ConcreteCategory.comp_apply])

/-- The simplex underlying `SSet.comma.leg`. -/
lemma leg_edge (v : (comma i b) _⦋0⦌) : (leg v).edge =
    yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 _) (yonedaEquiv.symm v) ≫
      coneMap i b) :=
  (rfl)

/-- Reindexing does not change the simplex underlying the leg of a vertex. -/
lemma leg_map_edge {A' : SSet.{u}} {i' : A' ⟶ B} (a : A' ⟶ A) (h : a ≫ i = i')
    (v : (comma i' b) _⦋0⦌) : (leg ((map a h).app _ v)).edge = (leg v).edge := by
  rw [leg_edge, leg_edge, ← yonedaEquiv_symm_comp, ← Category.id_comp (𝟙 Δ[0]),
    join.map_comp_assoc, map_coneMap, Category.id_comp]

/-- The tautological cone restricted to a vertex is given by the leg of this vertex. -/
lemma map_id_comp_coneMap (v : (comma i b) _⦋0⦌) :
    join.map (𝟙 _) (yonedaEquiv.symm v) ≫ coneMap i b =
      (join.coneIso 0).hom ≫ yonedaEquiv.symm (leg v).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, join.coneIso_zero, Iso.hom_inv_id_assoc]

/-- Every edge from `b` to `i a` is the leg of a vertex over `a`. -/
lemma exists_leg_edge_eq (a : A _⦋0⦌) (e : B.Edge b (i.app _ a)) :
    ∃ v : (comma i b) _⦋0⦌, (π i b).app _ v = a ∧ (leg v).edge = e.edge := by
  let τ := (join.coneEdgeEquiv (i.app _ a) b).symm e
  let F : Δ[0] ⟶ comma i b := lift (const a) τ.val τ.property.1
    (τ.property.2.trans (const_comp _ _).symm)
  refine ⟨yonedaEquiv F, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, lift_π, yonedaEquiv_const]
  · rw [leg_edge, Equiv.symm_apply_apply, map_lift_coneMap, join.coneEdgeEquiv_symm_apply_coe,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- An edge of the comma simplicial set gives a commutative triangle of legs. -/
noncomputable def legCompStruct {v w : (comma i b) _⦋0⦌} (e : (comma i b).Edge v w) :
    Edge.CompStruct (leg v) ((e.map (π i b)).map i) (leg w) :=
  have key (j : Fin 2) : B.δ j.succ (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ coneMap i b)) =
      (leg ((comma i b).δ j e.edge)).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_succ_comp_coneIso_inv_assoc, leg_edge,
      join.coneIso_zero, ← join.map_comp_assoc, Category.id_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm]
  Edge.CompStruct.mk (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ coneMap i b))
    ((key 1).trans (by rw [e.src_eq]))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_zero_comp_coneIso_inv_assoc,
        join.inr_map_assoc, inr_coneMap, yonedaEquiv_comp, Equiv.apply_symm_apply,
        Edge.map_edge, Edge.map_edge, NatTrans.comp_app, ConcreteCategory.comp_apply])
    ((key 0).trans (by rw [e.tgt_eq]))

/-- A commutative triangle of legs gives an edge of the comma simplicial set. -/
lemma exists_edge_of_compStruct {v w : (comma i b) _⦋0⦌}
    (f : A.Edge ((π i b).app _ v) ((π i b).app _ w))
    (h : Edge.CompStruct (leg v) (f.map i) (leg w)) :
    ∃ e : (comma i b).Edge v w, (e.map (π i b)).edge = f.edge := by
  let σ := yonedaEquiv.symm h.simplex
  have hσ (j : Fin 2) (x : (comma i b) _⦋0⦌) (hx : B.δ j.succ h.simplex = (leg x).edge) :
      join.map (𝟙 _) (stdSimplex.δ j) ≫ (join.coneIso 1).hom ≫ σ =
        join.map (𝟙 _) (yonedaEquiv.symm x) ≫ coneMap i b := by
    rw [map_id_comp_coneMap, ← hx, ← stdSimplex.δ_comp_yonedaEquiv_symm, ← Iso.inv_comp_eq,
      ← join.δ_succ_comp_coneIso_inv_assoc, Iso.inv_hom_id_assoc]
  have h₀ : join.inl _ _ ≫ (join.coneIso 1).hom ≫ σ = const b := by
    have := congrArg (join.inl _ _ ≫ ·) (hσ 1 v h.d₂)
    simpa only [join.inl_map_assoc, Category.id_comp, inl_coneMap] using this
  have h₁ : join.inr _ _ ≫ (join.coneIso 1).hom ≫ σ = yonedaEquiv.symm f.edge ≫ i := by
    rw [join.inr_comp_coneIso_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h.d₀,
      yonedaEquiv_symm_comp, Edge.map_edge]
  let F : Δ[1] ⟶ comma i b := lift (yonedaEquiv.symm f.edge) _ h₀ h₁
  have key (j : Fin 2) (x : (comma i b) _⦋0⦌) (hx : A.δ j f.edge = (π i b).app _ x)
      (hx' : B.δ j.succ h.simplex = (leg x).edge) :
      (comma i b).δ j (yonedaEquiv F) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
    apply hom_ext
    · rw [Category.assoc, lift_π, stdSimplex.δ_comp_yonedaEquiv_symm, hx, yonedaEquiv_symm_comp]
    · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc, map_lift_coneMap, Category.id_comp,
        hσ j x hx']
  refine ⟨Edge.mk (yonedaEquiv F) (key 1 v f.src_eq h.d₂) (key 0 w f.tgt_eq h.d₁), ?_⟩
  rw [Edge.map_edge]
  change (π i b).app _ (yonedaEquiv F) = _
  rw [← yonedaEquiv_comp, lift_π, Equiv.apply_symm_apply]

/-- There is an edge between two vertices of the comma simplicial set of a quasicategory exactly
when there is an edge between their images in `A` compatible with the legs. -/
theorem nonempty_edge_iff [B.Quasicategory] {v w : (comma i b) _⦋0⦌} :
    Nonempty ((comma i b).Edge v w) ↔ ∃ f : A.Edge ((π i b).app _ v) ((π i b).app _ w),
      homMk (leg v) ≫ homMk (f.map i) = homMk (leg w) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.map _, homMk_comp_homMk (legCompStruct e)⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨h⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hf
  obtain ⟨e, -⟩ := exists_edge_of_compStruct f h
  exact ⟨e⟩

/-- A version of `SSet.comma.nonempty_edge_iff` for a vertex `v` which is only known to lie over `a`
and to have a leg with the same underlying simplex as `u`. -/
lemma nonempty_edge_of_leg_edge_eq [B.Quasicategory] {v w : (comma i b) _⦋0⦌} {a : A _⦋0⦌}
    (hv : (π i b).app _ v = a) {u : B.Edge b (i.app _ a)} (hu : (leg v).edge = u.edge)
    (f : A.Edge a ((π i b).app _ w)) (h : homMk u ≫ homMk (f.map i) = homMk (leg w)) :
    Nonempty ((comma i b).Edge v w) := by
  subst hv
  obtain rfl : leg v = u := Edge.ext hu
  exact nonempty_edge_iff.2 ⟨f, h⟩

/-- Composing the leg of a vertex of `A ×_B B_{b/}` with the leg of a cocone under `i` gives a
morphism in the homotopy category which only depends on the connected component of the vertex. -/
theorem homMk_leg_comp_homMk_leg_eq (d : (coslice i) _⦋0⦌) {v w : (comma i b) _⦋0⦌}
    (h : π₀.mk v = π₀.mk w) :
    homMk (leg v) ≫ homMk (coslice.leg d ((π i b).app _ v)) =
      homMk (leg w) ≫ homMk (coslice.leg d ((π i b).app _ w)) := by
  let φ : π₀ (comma i b) → (mk b ⟶ mk ((coslice.π i).app _ d)) :=
    π₀.lift (fun v ↦ homMk (leg v) ≫ homMk (coslice.leg d ((π i b).app _ v))) fun v w e ↦ by
      rw [← homMk_comp_homMk (legCompStruct e), Category.assoc]
      exact congrArg (homMk _ ≫ ·)
        (homMk_comp_homMk (coslice.legMapCompStruct d (e.map (π i b)))).symm
  exact congrArg φ h

end comma

end SSet
