/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Pullback
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PastingExistence
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Pointwise

/-!
# The geometric setup on tuples
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace SSet

namespace tuple

open finPointedOp

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- A map of tuples over an isomorphism of finite pointed sets is an equivalence if its components
are equivalences. -/
theorem isEquivalence_of_component {f : (tuple C) _⦋1⦌}
    (hf : (Edge.mk' ((proj C).app _ f)).IsEquivalence)
    (h : ∀ a ha, (Edge.mk' (component f a ha)).IsEquivalence) : (Edge.mk' f).IsEquivalence := by
  let c : join Δ[0] Δ[0] ⟶ tuple C := (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f
  have hp (p : (Δ[0] : SSet.{u}) _⦋0⦌) : p = conePoint :=
    stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  have hc : c.app _ (join.mixed conePoint conePoint) = f := by
    have : (yonedaEquiv.symm conePoint : Δ[0] ⟶ (Δ[0] : SSet.{u})) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [join.mixed, ← yonedaEquiv_comp, this, join.map_id, Category.comp_id,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hb : (c ≫ proj C).app _ (join.mixed conePoint conePoint) = (proj C).app _ f := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hc]
  have hδ₀ : finPointedOp.δ 0 ((proj C).app _ f) =
      (c ≫ proj C).app _ ((join.inr _ _).app _ conePoint) := by
    rw [← hb, ← δ_naturality_apply, join.δ_zero_mixed]
  have hS (x) (hx : IsElement (c ≫ proj C) x) : ∃ S : Coordinate (c ≫ proj C) x,
      IsLimitCone (S.cone c rfl) := by
    have h₁ : IsValid (finPointedOp.δ 1 ((proj C).app _ f)) x := by
      rw [← hb, ← δ_naturality_apply, join.δ_one_mixed, IsValid, ← σ_naturality_apply,
        ← σ_naturality_apply]
      refine Eq.trans (congrArg (edgeAct · x) ?_) hx.1
      refine congrArg ((c ≫ proj C).app _) (congrArg ((join.inl _ _).app _) ?_)
      exact stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨a, ha, hax⟩ := exists_isValid_edgeAct_eq hf h₁
    let S : Coordinate (c ≫ proj C) x := Coordinate.ofMono (𝟙 _) (fun _ s _ ↦ ⟨s, rfl⟩)
      (fun _ ↦ a) hx (fun p l ↦ by
        obtain rfl := hp p
        obtain rfl := hp l
        exact (congrArg (edgeAct · a) hb).trans hax)
      (fun p k a' ha' hk ↦ ⟨k, rfl, by
        obtain rfl := hp p
        obtain rfl := hp k
        rw [← hδ₀] at ha'
        rw [hb] at hk
        exact eq_of_edgeAct_eq hf ha ha' (hax.trans hk.symm)⟩)
    refine ⟨S, (isLimitCone_iff_of_point (S.cone c rfl) conePoint).2 ?_⟩
    have hn : edgeAct ((proj C).app _ (c.app _ (join.mixed conePoint conePoint))) a ≠ 0 := by
      rw [hc, hax]
      exact hx.2
    have := (S.cone_app_mixed c rfl conePoint conePoint hn).trans (component_congr hc rfl hn)
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.mk' _) this).2
      (h a (by rw [hax]; exact hx.2))
  choose S hS using hS
  have H := isLimitCone_of_coordinate (c := c) ((isLimitCone_iff_of_point _ conePoint).2
    (by rwa [hb])) S rfl hS
  rwa [isLimitCone_iff_of_point _ conePoint, hc] at H

end tuple

end SSet
