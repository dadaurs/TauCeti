/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Reflecting limits along conservative functors

A conservative functor reflects a limit if the diagram admits a limit that the functor preserves.
This is the dual of `TauCeti.AlgebraicTopology.Quasicategory.Limit.Conservative`; we state it for
limit cones and for pullback squares.

## Main results

* `SSet.slice.IsLimit.of_map`: reflection of limit cones.
* `SSet.IsPullbackSquare.of_comp`: reflection of pullback squares.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.7.3.5.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet

variable {X Y K : SSet.{u}} [Quasicategory X]

/-- **Reflection of limits by conservative functors.** Suppose a limit cone remains a limit after
applying a conservative functor. If the functor takes another cone to a limit, it was a limit
already. -/
theorem slice.IsLimit.of_map {p : K ⟶ X} {c d : (slice p) _⦋0⦌} {q : K ⟶ Y} (f : X ⟶ Y)
    [(mapHomotopyCategory f).ReflectsIsomorphisms] (h : 𝟙 K ≫ p ≫ f = q) (hc : IsLimit p c)
    (hfc : IsLimit q ((map (𝟙 K) f h).app _ c)) (hfd : IsLimit q ((map (𝟙 K) f h).app _ d)) :
    IsLimit p d := by
  obtain ⟨e⟩ := hc.nonempty_edge d
  rw [hc.isLimit_iff_isEquivalence_map_π e, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  apply (isIso_iff_of_reflects_iso _ (mapHomotopyCategory f)).1
  have he := (hfd.isEquivalence hfc (e.map (map (𝟙 K) f h))).map (π q)
  have he' : ((e.map (π p)).map f).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (map_π (𝟙 K) f h) _) e.edge
  exact he'.isIso_homotopyCategoryHomMk

/-- **Reflection of pullback squares by conservative functors.** Suppose that a pullback square `σ`
remains a pullback square after applying a conservative functor. If the functor takes another square
on the same cospan to a pullback square, it was a pullback square already. -/
theorem IsPullbackSquare.of_comp {σ τ : Δ[1] ⊗ Δ[1] ⟶ X} (f : X ⟶ Y)
    [(mapHomotopyCategory f).ReflectsIsomorphisms] (hσ : IsPullbackSquare σ)
    (h₁ : (square.edgeFst τ 1).edge = (square.edgeFst σ 1).edge)
    (h₂ : (square.edgeSnd τ 1).edge = (square.edgeSnd σ 1).edge)
    (hσ' : IsPullbackSquare (σ ≫ f)) (hτ' : IsPullbackSquare (τ ≫ f)) : IsPullbackSquare τ := by
  have hq := square.cospan_eq_of_edge_eq h₁ h₂
  let d : (slice (square.cospan σ)) _⦋0⦌ := slice.objEquiv.symm
    ⟨square.coneIso.hom ≫ τ, by rw [← square.cospan_def, hq]⟩
  have hd : (slice.objEquiv d).val = square.coneIso.hom ≫ τ := by
    rw [Equiv.apply_symm_apply]
  have key (ρ : Δ[1] ⊗ Δ[1] ⟶ X) (c : (slice (square.cospan σ)) _⦋0⦌)
      (hc : (slice.objEquiv c).val = square.coneIso.hom ≫ ρ) (hρ : IsPullbackSquare (ρ ≫ f)) :
      slice.IsLimit _ ((slice.map (𝟙 _) f rfl).app _ c) :=
    ((isPullbackSquare_iff _).1 hρ).of_val_eq (by
      rw [square.objEquiv_cone, slice.objEquiv_map_app_coe, hc, join.map_id, Category.id_comp,
        Category.assoc])
  refine (isPullbackSquare_iff τ).2 ?_
  exact (((isPullbackSquare_iff σ).1 hσ).of_map f rfl (key σ _ (square.objEquiv_cone σ) hσ')
    (key τ d hd hτ')).of_val_eq (hd.trans (square.objEquiv_cone τ).symm)

end SSet
