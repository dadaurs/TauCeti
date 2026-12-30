/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckResolution
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Functors out of the source of a monadic functor

Let `F ⊣ G` be an adjunction of quasicategories, with `F : C ⟶ D`, such that `G` is conservative,
`D` has geometric realizations and `G` preserves them. A functor `T : D ⟶ E` which preserves
geometric realizations preserves the colimits of shape `K` if `F ≫ T` does, provided that `G` and
`F ≫ G` preserve them (`CategoryTheory.Bicategory.Adjunction.isColimitCocone_comp_of_isBarrBeck`).

For the proof, a colimit cocone in `D` is an object of `Fun(K ⋆ Δ[0], D)`. It is the realization of
the cocones `F (G F)ⁿ G`, whose images under `T` are colimit cocones, and colimits commute with
colimits.

## Main results

* `SSet.isColimitCocone_of_forall_isColimitCocone`: a realization of colimit cocones is a colimit
  cocone.
* `SSet.isBarrBeck_postcomposition`: postcomposition with a monadic functor which preserves
  realizations satisfies the Barr–Beck condition.
* `CategoryTheory.Bicategory.Adjunction.isColimitCocone_comp_of_isBarrBeck`: the criterion.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.7.3.14 and Corollary 4.4.2.15.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory MonoidalClosed SSet SSet.QCat

namespace SSet

/-- **A colimit of colimit cocones is a colimit cocone.** Let `ψ` be a cocone in the quasicategory
of cocones of shape `K` in `E` whose values are colimit cocones. If the terms of the diagram are
colimit cocones, then so is every cocone equivalent to the cone point. -/
theorem isColimitCocone_of_forall_isColimitCocone {E K L : SSet.{u}} [E.Quasicategory]
    {ψ : join L Δ[0] ⟶ (ihom (join K Δ[0])).obj E}
    (hψ : ∀ s, IsColimitCocone (ψ ≫ evalAt s E))
    (h : ∀ k, IsColimitCocone (ihomObj₀Equiv _ E ((join.inl _ _ ≫ ψ).app _ k)))
    {φ : join K Δ[0] ⟶ E}
    (e : Edge (yonedaEquiv (join.inr _ _ ≫ ψ)) ((ihomObj₀Equiv _ E).symm φ))
    (he : e.IsEquivalence) : IsColimitCocone φ := by
  let c : (coslice (join.inl _ _ ≫ ψ)) _⦋0⦌ := coslice.objEquiv.symm ⟨ψ, rfl⟩
  have hc : (coslice.objEquiv c).val = ψ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₁ := coslice.isColimit_of_forall_isColimit c (fun s ↦
    (isColimitCocone_comp_iff c (evalAt s E) (Category.id_comp _)).1 (by rw [hc]; exact hψ s))
    fun k ↦ (isColimitCocone_iff_of_eq rfl).1 (h k)
  rw [← isColimitCocone_iff_of_eq rfl, coslice.π_app, hc] at h₁
  exact (isColimitCocone_iff_of_isEquivalence (a := e.ofEq (Equiv.symm_apply_apply _ _).symm rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 he)).1 h₁

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D E : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Diagrams in the source of a monadic functor.** Let `G : D ⟶ C` be a conservative functor which
preserves geometric realizations, which exist in `D`. Then postcomposition with `G` satisfies the
Barr–Beck condition as a functor between quasicategories of diagrams. -/
theorem _root_.SSet.isBarrBeck_postcomposition (S : SSet.{u}) (G : D ⟶ C)
    (hc : ∀ ⦃x y : D.obj _⦋0⦌⦄ (e : Edge x y), (e.map G.hom).IsEquivalence → e.IsEquivalence)
    (hD : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) D.obj)
    (hG : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) G.hom) :
    IsBarrBeck (postcomposition S G).hom where
  isEquivalence_of_map x y e he := by
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun s ↦ hc _ ?_
    have h := (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).1 he s
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ihom_map_evalAt s G.hom) _) e.edge
  exists_isColimitCocone d _ := hD.hasColimitsOfShapes_ihom S ⟨⟩ d
  isColimitCocone_comp ψ _ hψ := isColimitCocone_of_forall_evalAt _ fun s ↦ by
    change IsColimitCocone ((ψ ≫ (ihom S).map G.hom) ≫ evalAt s C.obj)
    rw [Category.assoc, ihom_map_evalAt, ← Category.assoc]
    exact hG ⟨⟩ _ (hD.preservesColimitsOfShapes_evalAt s ⟨⟩ _ hψ)

/-- **Functors out of the source of a monadic functor.** Let `F ⊣ G` be an adjunction such that `G`
is conservative and preserves geometric realizations, which exist in `D`. Let `T : D ⟶ E` be a
functor which preserves geometric realizations. If `G`, `F ≫ G` and `F ≫ T` preserve the colimits of
shape `K`, then so does `T`. -/
theorem isColimitCocone_comp_of_isBarrBeck (adj : Bicategory.Adjunction F G)
    (hc : ∀ ⦃x y : D.obj _⦋0⦌⦄ (e : Edge x y), (e.map G.hom).IsEquivalence → e.IsEquivalence)
    (hD : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) D.obj)
    (hG : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) G.hom)
    (T : D ⟶ E) (hT : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) T.hom)
    {K : SSet.{u}}
    (h₁ : ∀ φ : join K Δ[0] ⟶ D.obj, IsColimitCocone φ → IsColimitCocone (φ ≫ G.hom))
    (h₂ : ∀ φ : join K Δ[0] ⟶ C.obj, IsColimitCocone φ → IsColimitCocone (φ ≫ F.hom ≫ G.hom))
    (h₃ : ∀ φ : join K Δ[0] ⟶ C.obj, IsColimitCocone φ → IsColimitCocone (φ ≫ F.hom ≫ T.hom))
    {φ : join K Δ[0] ⟶ D.obj} (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ T.hom) := by
  let S := join K Δ[0]
  have key (ψ : join simplicialShape.{u} Δ[0] ⟶ (ihom S).obj D.obj) (hψ : IsColimitCocone ψ) (s) :
      IsColimitCocone ((ψ ≫ (ihom S).map T.hom) ≫ evalAt s E.obj) := by
    rw [Category.assoc, ihom_map_evalAt, ← Category.assoc]
    exact hT ⟨⟩ _ (hD.preservesColimitsOfShapes_evalAt s ⟨⟩ _ hψ)
  obtain ⟨ψ, hψ, -, ⟨e, he⟩, hk⟩ := (adj.postcompose S).exists_isColimitCocone_of_isBarrBeck
    (isBarrBeck_postcomposition S G hc hD hG) ((ihomObj₀Equiv _ _).symm φ)
  refine isColimitCocone_of_forall_isColimitCocone (key ψ hψ) (fun k ↦ ?_)
    ((e.map ((ihom S).map T.hom)).ofEq
      (by rw [← SSet.yonedaEquiv_comp, Category.assoc])
      (by rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]))
        ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map _))
  obtain ⟨n, i, hi⟩ := hk k
  -- The terms of the resolution are colimit cocones.
  have hn : ∀ (n : ℕ) (x : ((ihom S).obj C.obj) _⦋0⦌), IsColimitCocone (ihomObj₀Equiv _ _ x) →
      IsColimitCocone (ihomObj₀Equiv _ _
        ((((postcomposition S F).hom ≫ (postcomposition S G).hom).app (op ⦋0⦌))^[n] x)) := by
    intro n
    induction n with
    | zero => exact fun _ hx ↦ hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      refine ih _ ?_
      have h := h₂ _ hx
      rw [← Category.assoc, ← ihomObj₀Equiv_ihom_map_app, ← ihomObj₀Equiv_ihom_map_app] at h
      rwa [NatTrans.comp_app_apply]
  have h₄ := h₃ _ (hn n _ (by
    rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
    exact h₁ φ hφ))
  refine (isColimitCocone_iff_of_isEquivalence (a := (i.map ((ihom S).map T.hom)).ofEq ?_ ?_)
    ((Edge.isEquivalence_ofEq_iff _ _).2 (hi.map _))).1 h₄
  · rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app]
    exact (congrArg (· ≫ T.hom) (ihomObj₀Equiv_ihom_map_app _ F.hom _)).trans
      (Category.assoc _ _ _)
  · rw [Equiv.symm_apply_apply]
    rfl

end CategoryTheory.Bicategory.Adjunction
