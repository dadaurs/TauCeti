/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# A compact colimit is a retract of a term

An edge from a compact object to the colimit of a filtered diagram factors up to homotopy through a
leg of the colimit cocone (`SSet.IsCardinalCompact.exists_homMk_comp_homMk_leg_eq`). Indeed, it
comes from a component of the comma simplicial set over the base diagram, and composing the arrows
in this component with the legs of the cocone gives the factorization. Only surjectivity on
connected components is needed. If the colimit is itself compact, factoring the identity shows that
it is a retract of a term in the homotopy category (`SSet.IsCardinalCompact.exists_retract`).
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {K L C : SSet.{u}} {p : K ⟶ C} {q : L ⟶ C}

namespace coslice

/-- Any cocone, viewed as a diagram on the join, has a further cocone with invertible
leg at the old apex. Collapse the last two vertices to one. -/
theorem exists_isIso_homMk_leg_inr (q : join K Δ[0] ⟶ C) :
    ∃ d : (coslice q) _⦋0⦌, IsIso (homMk (leg d (yonedaEquiv (join.inr K Δ[0])))) := by
  let t := stdSimplex.isTerminalObj₀.from (join Δ[0] Δ[0] : SSet.{u})
  let r := (join.associator K Δ[0] Δ[0]).hom ≫ join.map (𝟙 K) t
  have hr : join.inl _ _ ≫ r ≫ q = q := by
    rw [Category.assoc, join.inl_associator_hom_assoc, ← join.map_comp_assoc,
      stdSimplex.isTerminalObj₀.hom_ext (join.inl _ _ ≫ t) (𝟙 _), Category.comp_id,
      join.map_id, Category.id_comp]
  let d : (coslice q) _⦋0⦌ := objEquiv.symm ⟨r ≫ q, hr⟩
  refine ⟨d, (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq
    (e' := Edge.id (yonedaEquiv (join.inr K Δ[0] ≫ q))) ?_).2 (by rw [homMk_id]; infer_instance)⟩
  rw [leg_edge, Equiv.symm_apply_apply]
  simp only [d, r, Equiv.apply_symm_apply, Category.assoc]
  rw [← join.inr_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    join.inr_map_assoc, ← Category.assoc, ← Category.assoc]
  rw [stdSimplex.isTerminalObj₀.hom_ext ((join.stdSimplexIso 0 0).inv ≫ t)
    (const (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))), Category.assoc, const_comp, yonedaEquiv_const_one]
  rw [← yonedaEquiv_comp, Category.id_comp]

end coslice

/-- **Factorization through a term of a filtered diagram.** An edge from a `κ`-compact vertex to the
colimit of a small `κ`-filtered diagram factors, up to homotopy, through the leg of the colimit
cocone at some vertex. -/
theorem IsCardinalCompact.exists_homMk_comp_homMk_leg_eq (κ : Cardinal.{w})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) {x : C _⦋0⦌} [IsCardinalCompact x κ]
    (e : C.Edge x ((coslice.π p).app _ c)) :
    ∃ (k : K _⦋0⦌) (u : C.Edge x (p.app _ k)),
      homMk u ≫ homMk (coslice.leg c k) = homMk e := by
  let q := (coslice.objEquiv c).val
  let j₀ := yonedaEquiv (join.inr K Δ[0])
  have hj : q.app _ j₀ = (coslice.π p).app _ c := coslice.objEquiv_coe_app_inr c
  obtain ⟨d, hd⟩ := coslice.exists_isIso_homMk_leg_inr q
  -- The edge `e` is a vertex `v` of the comma simplicial set of `q`, whose component meets the
  -- comma simplicial set of `p`.
  obtain ⟨v, hv, hve⟩ := comma.exists_leg_edge_eq (i := q) j₀ (e.ofEq rfl hj.symm)
  have := isWeakHomotopyEquivalence_map (x := x) κ hc
  obtain ⟨w, hw⟩ := (IsWeakHomotopyEquivalence.bijective_mapπ₀ (comma.map (b := x)
    (join.inl K Δ[0]) (coslice.objEquiv c).property)).surjective (π₀.mk v)
  obtain ⟨w, rfl⟩ := π₀.mk_surjective w
  rw [mapπ₀_mk] at hw
  let k := (comma.π p x).app _ w
  have hk : (comma.π q x).app _ ((comma.map (join.inl K Δ[0]) (coslice.objEquiv c).property).app _
      w) = (join.inl K Δ[0]).app _ k := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, comma.map_π]
    rfl
  have hpk : q.app _ ((join.inl K Δ[0]).app _ k) = p.app _ k := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, (coslice.objEquiv c).property]
  let l : C.Edge ((coslice.π p).app _ c) _ := (coslice.leg d j₀).ofEq hj rfl
  let m : C.Edge (p.app _ k) _ := (coslice.leg d ((join.inl K Δ[0]).app _ k)).ofEq hpk rfl
  have : IsIso (homMk l) := 
    (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq (Edge.ofEq_edge _ hj rfl).symm).1 hd
  have hm : homMk (coslice.leg c k) ≫ homMk l = homMk m := by
    let t : (coslice (join.inl K Δ[0])) _⦋0⦌ := coslice.objEquiv.symm ⟨𝟙 _, Category.comp_id _⟩
    have ht : (coslice.π _).app _ t = j₀ := by
      rw [coslice.π_app, Equiv.apply_symm_apply, Category.comp_id]
    refine homMk_comp_homMk_eq_of_edge_eq (g := coslice.leg d _) ?_ ?_
      (Edge.ofEq_edge _ hpk rfl).symm
      (homMk_comp_homMk (coslice.legMapCompStruct d (coslice.leg t k)))
    · rw [Edge.map_edge, coslice.leg_edge, coslice.leg_edge, Equiv.apply_symm_apply,
        Category.comp_id, ← yonedaEquiv_comp, Category.assoc]
    · exact (congrArg (fun a ↦ (coslice.leg d a).edge) ht).trans (Edge.ofEq_edge _ hj rfl).symm
  have hu : homMk (comma.leg w) ≫ homMk m = homMk e ≫ homMk l :=
    homMk_comp_homMk_eq_comp_of_edge_eq (comma.leg_map_edge _ _ _)
      ((congrArg (fun a ↦ (coslice.leg d a).edge) hk).trans (Edge.ofEq_edge _ hpk rfl).symm)
      (hve.trans (Edge.ofEq_edge _ rfl hj.symm))
      ((congrArg (fun a ↦ (coslice.leg d a).edge) hv).trans (Edge.ofEq_edge _ hj rfl).symm)
      (comma.homMk_leg_comp_homMk_leg_eq d hw)
  refine ⟨k, comma.leg w, ?_⟩
  rw [← cancel_mono (homMk l), Category.assoc, hm, hu]

/-- If the colimit of a small `κ`-filtered diagram is `κ`-compact, it is a retract of one
of the terms of the diagram in the homotopy category. The terms need not be compact. -/
theorem IsCardinalCompact.exists_retract (κ : Cardinal.{w})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c)
    [IsCardinalCompact ((coslice.π p).app _ c) κ] :
    ∃ k : K _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk ((coslice.π p).app _ c))
      (HomotopyCategory.mk (p.app _ k))) := by
  obtain ⟨k, u, hu⟩ := exists_homMk_comp_homMk_leg_eq κ hc (.id _)
  exact ⟨k, ⟨⟨homMk u, homMk (coslice.leg c k), hu.trans (homMk_id _)⟩⟩⟩

end SSet
