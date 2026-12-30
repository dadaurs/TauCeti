/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckComparison
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence

/-!
# Endofunctors over the base of a monadic functor

Let `W : E ⟶ C` be a functor which satisfies the conditions of the Barr–Beck–Lurie theorem. We show
that an endofunctor `V` of `E` with `W ∘ V ≃ W` is an equivalence if it preserves the free objects.
For this we show that adjunctions, universal arrows and the Barr–Beck condition are invariant under
natural equivalences.

## Main definitions and results

* `CategoryTheory.Bicategory.Adjunction.ofRightIso`: transport along an isomorphism of right
  adjoints.
* `SSet.IsUniversalArrow.of_homotopy`, `SSet.IsBarrBeck.of_homotopy`: invariance under natural
  equivalences.
* `SSet.QCat.isCategoricalEquivalence_of_homotopy`: the criterion for endofunctors.

## References

* J. Lurie, *Higher Algebra*, Corollary 4.7.3.16.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- An adjunction can be transported along an isomorphism of right adjoints. -/
def Adjunction.ofRightIso (adj : Bicategory.Adjunction f g) (α : g ≅ g') :
    Bicategory.Adjunction f g' where
  unit := adj.unit ≫ f ◁ α.hom
  counit := α.inv ▷ f ≫ adj.counit
  left_triangle := by
    rw [← adj.left_triangle]
    dsimp only [leftZigzag]
    calc _ = adj.unit ▷ f ⊗≫ f ◁ ((α.hom ≫ α.inv) ▷ f) ⊗≫ f ◁ adj.counit := by bicategory
      _ = _ := by rw [α.hom_inv_id]; bicategory
  right_triangle := by
    dsimp only [rightZigzag]
    calc _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ ((g' ≫ f) ◁ α.hom ≫ (α.inv ▷ f) ▷ g') ⊗≫
          adj.counit ▷ g' := by bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ α.inv ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ α.hom ≫
          adj.counit ▷ g') := by rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ α.inv ▷ 𝟙 _ ⊗≫ (rightZigzag adj.unit adj.counit) ⊗≫ 𝟙 _ ◁ α.hom := by
        rw [whisker_exchange, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (α.inv ≫ α.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [α.inv_hom_id]; bicategory

end CategoryTheory.Bicategory

namespace SSet

open HomotopyCategory

/-- Universal arrows are invariant under natural equivalences. -/
lemma IsUniversalArrow.of_homotopy {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {R R' : D ⟶ C} (γ : Homotopy R R') (hγ : ∀ d, (γ.component d).IsEquivalence) {c : C _⦋0⦌}
    {d : D _⦋0⦌} {η : Edge c (R.app _ d)} (hη : IsUniversalArrow R η) {η' : Edge c (R'.app _ d)}
    (h : homMk η' = homMk η ≫ homMk (γ.component d)) : IsUniversalArrow R' η' := by
  intro e
  have he : IsIso (homMk (γ.component e)) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hγ e)
  have hb : Function.Bijective fun φ : HomotopyCategory.mk c ⟶ .mk (R.app _ e) ↦
      φ ≫ homMk (γ.component e) := (asIso (homMk (γ.component e))).homToEquiv.bijective
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp (hb.comp (hη e))
  obtain ⟨φ, rfl⟩ := homMk_surjective φ
  refine (Category.assoc _ _ _).trans ?_
  rw [h]
  exact (congrArg (homMk η ≫ ·) (γ.homMk_component_naturality φ)).trans (Category.assoc _ _ _).symm

/-- Split simplicial objects are invariant under equivalence. -/
lemma IsSplitSimplicialObject.of_equivalentFunctors {C : SSet.{u}} [C.Quasicategory]
    {p p' : simplicialShape.{u} ⟶ C} (hp : IsSplitSimplicialObject p)
    (h : EquivalentFunctors p p') : IsSplitSimplicialObject p' := by
  obtain ⟨S, rfl⟩ := (isSplitSimplicialObject_iff _).1 hp
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h
  obtain ⟨S', -, -, h'⟩ := exists_comp_eq_of_isEquivalence simplicialShape.toSplit S e he
  exact (isSplitSimplicialObject_iff _).2 ⟨S', h'⟩

/-- The Barr–Beck condition is invariant under natural equivalences. -/
theorem IsBarrBeck.of_homotopy {C D : SSet.{u}} [C.Quasicategory] {G G' : D ⟶ C}
    (hG : IsBarrBeck G) (γ : Homotopy G G') (hγ : ∀ d, (γ.component d).IsEquivalence) :
    IsBarrBeck G' := by
  have h := EquivalentFunctors.of_homotopy γ hγ
  refine ⟨fun x y e he ↦ hG.isEquivalence_of_map e ?_, fun p hp ↦
    hG.exists_isColimitCocone p (hp.of_equivalentFunctors (h.symm.comp_left p)), fun φ hp hφ ↦ ?_⟩
  · have hx := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hγ x)
    have hy := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hγ y)
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at he ⊢
    have hn := γ.homMk_component_naturality e
    rw [← IsIso.eq_comp_inv] at hn
    rw [hn]
    infer_instance
  · exact (isColimitCocone_iff_of_homotopy (γ.precomp φ) fun k ↦ by
      rw [Homotopy.component_precomp]
      exact hγ _).1 (hG.isColimitCocone_comp φ
        (hp.of_equivalentFunctors (h.symm.comp_left _)) hφ)

/-- **Comparison of monadic functors, up to homotopy.** Let `W : E ⟶ C` satisfy the Barr–Beck
condition, with left adjoint `L`, and let `V : E ⟶ E` be an endofunctor with a natural equivalence
`γ : W ⟶ W ∘ V`. If for each `c` there are a universal arrow `η : c ⟶ W d` and an equivalence
`e : d ⟶ V d` such that `γ` and `W e` agree on `η`, then `V` is a categorical equivalence. -/
theorem QCat.isCategoricalEquivalence_of_homotopy {C E : QCat.{u}} {L : C ⟶ E} {V : E ⟶ E}
    {W : E ⟶ C} (adj : Bicategory.Adjunction L W) (hW : IsBarrBeck W.hom)
    (γ : Homotopy W.hom (V.hom ≫ W.hom)) (hγ : ∀ d, (γ.component d).IsEquivalence)
    (h : ∀ c : C.obj _⦋0⦌, ∃ (d : E.obj _⦋0⦌) (η : Edge c (W.hom.app _ d))
      (e : Edge d (V.hom.app _ d)), IsUniversalArrow W.hom η ∧ e.IsEquivalence ∧
        homMk η ≫ homMk (γ.component _) = homMk η ≫ homMk (e.map W.hom)) :
    IsCategoricalEquivalence V := by
  have hi : IsIso (Homotopy.homotopyClass₂ (f := W) (g := V ≫ W) γ) :=
    (Homotopy.isIso_homotopyClass₂_iff_forall (f := W) (g := V ≫ W) γ).2 hγ
  refine isCategoricalEquivalence_of_isBarrBeck (adj.ofRightIso (@asIso _ _ _ _
    (Homotopy.homotopyClass₂ (f := W) (g := V ≫ W) γ) hi)) adj (hW.of_homotopy γ hγ) hW fun c ↦ ?_
  obtain ⟨d, η, e, hη, he, hc⟩ := h c
  obtain ⟨u, hu⟩ : ∃ u : Edge c (W.hom.app _ (L.hom.app _ c)),
    homMk u = adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) := homMk_surjective _
  obtain ⟨θ, hθ, hθ'⟩ := adj.exists_isEquivalence_of_isUniversalArrow hη hu.symm
  have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hθ
  have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hθ.map V.hom)
  have h₃ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ((hθ.map V.hom).map W.hom)
  have h₄ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 he
  have hu' := adj.isUniversalArrow_unit hu.symm
  obtain ⟨u', hu''⟩ := homMk_surjective (homMk u ≫ homMk (γ.component (L.hom.app _ c)))
  refine ⟨u', hu'.of_homotopy γ hγ hu'', IsUniversalArrow.comp_isIso hu'
    ((homMk θ ≫ homMk e) ≫ inv (homMk (θ.map V.hom))) inferInstance ?_⟩
  refine (cancel_mono (homMk ((θ.map V.hom).map W.hom))).1 ?_
  have hn := γ.homMk_component_naturality θ
  have h₅ : (mapHomotopyCategory W.hom).map ((homMk θ ≫ homMk e) ≫ inv (homMk (θ.map V.hom))) ≫
      homMk ((θ.map V.hom).map W.hom) = homMk (θ.map W.hom) ≫ homMk (e.map W.hom) := by
    refine ((mapHomotopyCategory W.hom).map_comp _ (homMk (θ.map V.hom))).symm.trans ?_
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (mapHomotopyCategory W.hom).map_comp _ _
  refine (Category.assoc _ _ _).trans ((congrArg (homMk u ≫ ·) h₅).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ').trans (hc.symm.trans ?_))
  refine (congrArg (· ≫ _) hθ'.symm).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (homMk u ≫ ·) hn).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ _) hu''.symm

end SSet
