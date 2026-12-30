/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberLimit
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckResolution
import TauCeti.AlgebraicTopology.Quasicategory.Monad.ColimitPreservation

/-!
# Colimits in the source of a monadic functor

Let `F ⊣ G` be an adjunction of quasicategories, with `F : C ⟶ D`, such that `G` is conservative,
`D` has geometric realizations and `G` preserves them. If `C` has colimits of shape `K`, then so has
`D`. In contrast to
`CategoryTheory.Bicategory.Adjunction.exists_isColimitCocone_of_isBarrBeck_of_forall`, the
endofunctor `F ≫ G` need not preserve these colimits, and neither does `G`. This applies to the
underlying object of a commutative algebra, which does not preserve coproducts.

A diagram in `D` is a realization of free diagrams, that is, of diagrams which factor through `F`.
Free diagrams have colimits, since `F` preserves them. A colimit of diagrams which have colimits has
a colimit, because colimits commute with colimits.

## Main results

* `SSet.exists_isColimitCocone_of_forall_exists`: a colimit of diagrams which have colimits has a
  colimit.
* `CategoryTheory.Bicategory.Adjunction.hasColimitsOfShapes_of_isBarrBeck`: colimits in the source
  of a monadic functor which preserves realizations.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.3.3.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory MonoidalClosed SSet SSet.QCat

namespace SSet

/-- **A colimit of diagrams which have colimits has a colimit.** Let `φ` be a colimit cocone of
shape `L` in the quasicategory of diagrams of shape `K` in `E`, where `E` has colimits of shape `L`.
If the terms of the diagram have colimits in `E`, then so does every diagram equivalent to the cone
point. -/
theorem exists_isColimitCocone_of_forall_exists {E K L : SSet.{u}} [E.Quasicategory]
    (hE : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ L) E)
    {φ : join L Δ[0] ⟶ (ihom K).obj E} (hφ : IsColimitCocone φ)
    (h : ∀ l, ∃ ψ : join K Δ[0] ⟶ E,
      join.inl _ _ ≫ ψ = ihomObj₀Equiv _ E ((join.inl _ _ ≫ φ).app _ l) ∧ IsColimitCocone ψ)
    {f : K ⟶ E} (e : Edge (yonedaEquiv (join.inr _ _ ≫ φ)) ((ihomObj₀Equiv _ E).symm f))
    (he : e.IsEquivalence) :
    ∃ χ : join K Δ[0] ⟶ E, join.inl _ _ ≫ χ = f ∧ IsColimitCocone χ := by
  -- The colimits of the terms form a diagram of colimit cocones.
  let g : K ⟶ (ihom L).obj E := ihomSwapEquiv K L E (join.inl _ _ ≫ φ)
  have hg (l : L _⦋0⦌) : g ≫ evalAt l E = ihomObj₀Equiv _ E ((join.inl _ _ ≫ φ).app _ l) :=
    ihomSwapEquiv_evalAt _ _
  obtain ⟨c, hc⟩ := coslice.exists_forall_isColimit_evalAt (p := g) fun l ↦
    (exists_isColimitCocone_iff _).1 (by rw [hg]; exact h l)
  let Θ := (coslice.objEquiv c).val
  have hΘ : join.inl _ _ ≫ Θ = g := (coslice.objEquiv c).property
  have hΘc (l : L _⦋0⦌) : IsColimitCocone (Θ ≫ evalAt l E) :=
    (isColimitCocone_comp_iff c (evalAt l E) (Category.id_comp _)).2 (hc l)
  let S := join K Δ[0]
  obtain ⟨ψ, hψ, hψc⟩ := hE.hasColimitsOfShapes_ihom S ⟨⟩ (ihomSwapEquiv L S E Θ)
  -- Its colimit restricts to the given diagram.
  let r := (pre (join.inl K Δ[0])).app E
  have hr : join.inl _ _ ≫ ψ ≫ r = join.inl _ _ ≫ φ := by
    rw [← Category.assoc, hψ]
    apply (ihomSwapEquiv K L E).injective
    rw [ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply, hΘ]
  have hrc : IsColimitCocone (ψ ≫ r) := hE.preservesColimitsOfShapes_pre_app _ ⟨⟩ _ hψc
  obtain ⟨H, hH⟩ := (hrc.equivalentFunctors hφ hr).exists_homotopy
  obtain ⟨w, hw⟩ := (ihomObj₀Equiv S E).symm.surjective (yonedaEquiv (join.inr _ _ ≫ ψ))
  obtain ⟨x, hx⟩ := (ihomObj₀Equiv K E).symm.surjective (yonedaEquiv (join.inr _ _ ≫ φ))
  have h₁ : EquivalentFunctors (join.inl _ _ ≫ w) x := EquivalentFunctors.iff_exists_edge.2
    ⟨(H.component (yonedaEquiv (join.inr _ _))).ofEq
      (by
        rw [← pre_app_app_ihomObj₀Equiv_symm, hw, ← yonedaEquiv_comp, ← yonedaEquiv_comp,
          Category.assoc])
      (by rw [hx, ← yonedaEquiv_comp]), (Edge.isEquivalence_ofEq_iff _ _).2 (hH _)⟩
  have h₂ : EquivalentFunctors x f := EquivalentFunctors.iff_exists_edge.2
    ⟨e.ofEq hx.symm rfl, (Edge.isEquivalence_ofEq_iff _ _).2 he⟩
  obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 (h₁.trans h₂)
  obtain ⟨χ, b, hb, hχ⟩ := exists_comp_eq_of_isEquivalence (join.inl _ _) w a ha
  refine ⟨χ, hχ, isColimitCocone_of_forall_isColimitCocone
    (fun s ↦ hE.preservesColimitsOfShapes_evalAt s ⟨⟩ _ hψc) (fun l ↦ ?_) (b.ofEq hw rfl)
      ((Edge.isEquivalence_ofEq_iff _ _).2 hb)⟩
  rw [hψ, ihomObj₀Equiv_ihomSwapEquiv_app]
  exact hΘc l

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Colimits in the source of a monadic functor.** Let `F ⊣ G` be an adjunction such that `G` is
conservative and preserves geometric realizations, which exist in `D`. If `C` has colimits of the
shapes `K i`, then so has `D`. -/
theorem hasColimitsOfShapes_of_isBarrBeck (adj : Bicategory.Adjunction F G)
    (hc : ∀ ⦃x y : D.obj _⦋0⦌⦄ (e : Edge x y), (e.map G.hom).IsEquivalence → e.IsEquivalence)
    (hD : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) D.obj)
    (hG : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u}) G.hom)
    {ι : Type w} {K : ι → SSet.{u}} (hC : HasColimitsOfShapes K C.obj) :
    HasColimitsOfShapes K D.obj := fun i f ↦ by
  obtain ⟨φ, hφ, -, ⟨e, he⟩, hk⟩ := (adj.postcompose (K i)).exists_isColimitCocone_of_isBarrBeck
    (isBarrBeck_postcomposition (K i) G hc hD hG) ((ihomObj₀Equiv _ _).symm f)
  refine exists_isColimitCocone_of_forall_exists hD hφ (fun k ↦ ?_) e he
  obtain ⟨n, a, ha⟩ := hk k
  obtain ⟨y, hy⟩ := (ihomObj₀Equiv (K i) C.obj).symm.surjective
    ((((postcomposition (K i) F).hom ≫ (postcomposition (K i) G).hom).app (op ⦋0⦌))^[n]
      ((postcomposition (K i) G).hom.app _ ((ihomObj₀Equiv _ _).symm f)))
  obtain ⟨ψ, hψ, hψc⟩ := hC i y
  obtain ⟨χ, b, hb, hχ⟩ := exists_comp_eq_of_isEquivalence (join.inl _ _) (ψ ≫ F.hom)
    (f := ihomObj₀Equiv _ _ ((join.inl _ _ ≫ φ).app _ k))
    (a.ofEq (by
        rw [← hy, Equiv.eq_symm_apply]
        exact (ihomObj₀Equiv_ihom_map_app _ F.hom _).trans
          (by rw [Equiv.apply_symm_apply, ← hψ, Category.assoc]))
      (Equiv.symm_apply_apply _ _).symm) ((Edge.isEquivalence_ofEq_iff _ _).2 ha)
  exact ⟨χ, hχ, (EquivalentFunctors.iff_exists_edge.2 ⟨b, hb⟩).isColimitCocone_iff.1
    (adj.isColimitCocone_comp hψc)⟩

end CategoryTheory.Bicategory.Adjunction
