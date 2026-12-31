/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.ClassifyingMap
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Family
import TauCeti.AlgebraicTopology.Quasicategory.Classification.NerveDiagram
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FamilyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableTensorInclusion

/-!
# Equivalences in the base of the universal family

A morphism of `CAlg(Pr^L_κ)` is an equivalence if and only if it is an equivalence of the underlying
quasicategories. We prove this for the small model of `CAlg(Pr^L_κ)`: an edge is an equivalence if
the transition functor of the universal strict family over it is an equivalence.

## Main results

* `SSet.UniversalPresentableFamily.isEquivalence_map_lastVertex`

## References

* J. Lurie, *Higher Algebra*, Lemma 3.2.2.6.
-/

public section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators

open scoped Prod

private lemma edge_map_map {X Y Z : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) (f : X ⟶ Y)
    (g : Y ⟶ Z) : ((e.map f).map g).edge = (e.map (f ≫ g)).edge :=
  (Edge.map_edge _ _).trans ((congrArg (g.app _) (Edge.map_edge e f)).trans
    (Edge.map_edge e (f ≫ g)).symm)

attribute [local instance] uliftCategory

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}

private lemma map_lastVertices_eq (B : SSet.{u}) {n : ℕ} {P Q : ComposableArrows SimplexCategory n}
    (h : P = Q) {x : B.obj (op (P.obj (Fin.last n)))} {y : B.obj (op (Q.obj (Fin.last n)))}
    (hxy : HEq x y) : B.map P.lastVertices.op x = B.map Q.lastVertices.op y := by
  subst h
  exact congrArg _ (eq_of_heq hxy)

/-- The last vertex map is compatible with the universe lift. -/
private lemma lastVertex_down_eq (B : SSet.{u}) {t t' : SimplexIndex B} (g : t ⟶ t') :
    ((SimplexIndex.lastVertex (uliftFunctor.{u + 1}.obj B)).app (op ⦋1⦌)
      (nerve.edgeMk ((SimplexIndex.ofULiftEquivalence B).inverse.map
        (ULift.upFunctor.map g))).edge).down =
      (SimplexIndex.lastVertex B).app (op ⦋1⦌) (nerve.edgeMk g).edge := by
  have h₁ := SimplexIndex.lastVertex_app_eq_map (𝟭 _) (SimplexIndex.ofSimplex
    (X := nerve (SimplexIndex (uliftFunctor.{u + 1}.obj B))) (n := op ⦋1⦌) (nerve.edgeMk
      ((SimplexIndex.ofULiftEquivalence B).inverse.map (ULift.upFunctor.map g))).edge)
  have h₂ := SimplexIndex.lastVertex_app_eq_map (𝟭 _) (SimplexIndex.ofSimplex
    (X := nerve (SimplexIndex B)) (n := op ⦋1⦌) (nerve.edgeMk g).edge)
  refine (congrArg ULift.down h₁).trans (Eq.trans ?_ h₂.symm)
  refine map_lastVertices_eq B ?_ HEq.rfl
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Gabriel–Ulmer duality for commutative algebras reflects equivalences. -/
private lemma isEquivalence_map_of_quasiInverse {T : Type (w + 2)} [SmallCategory T]
    (Φ : nerve T ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)) {t t' : T} (f : t ⟶ t')
    (h : ((nerve.edgeMk (𝟙 (FinPointed.mk.{w + 2} 1) ×ₘ f)).map
      (commAlgebras.toDiagram (Φ ≫ functors.map (𝟙 _)
        (PresentableTensor.quasiInverse hκ hκ')))).IsEquivalence) :
    ((nerve.edgeMk f).map Φ).IsEquivalence := by
  have := RexTensor.symmetricMonoidal.{w, w + 1} hκ'
  refine commAlgebras.isEquivalence_map_of_toDiagram f ?_
  obtain ⟨s, hs, hs'⟩ := PresentableTensor.exists_quasiInverse_hom_eq hκ hκ'
  rw [PresentableFamily.toDiagram_comp_map, hs] at h
  have h₁ : ((nerve.edgeMk (𝟙 (FinPointed.mk.{w + 2} 1) ×ₘ f)).map
      (commAlgebras.toDiagram Φ ≫ s)).IsEquivalence :=
    PresentableTensor.isEquivalence_of_map_ι hκ hκ' 
      ((Edge.isEquivalence_iff_of_edge_eq (edge_map_map _ _ _).symm).1 h)
  have h₂ := h₁.map (PresentableTensor.toRexTensor κ)
  have h₃ := hs'.comp_left (commAlgebras.toDiagram Φ)
  refine (h₃.isEquivalence_map_iff _).1 
    ((Edge.isEquivalence_iff_of_edge_eq (edge_map_map _ _ _)).1 h₂)

/-- **Equivalences of commutative algebras in presentable quasicategories.** If the transition
functor of the universal family over a morphism of simplices is an equivalence, then the edge
between the last vertices is an equivalence. -/
theorem UniversalPresentableFamily.isEquivalence_map_lastVertex
    (S : UniversalPresentableFamily hκ hκ') {t t' : SimplexIndex S.base} (g : t ⟶ t')
    (hg : IsCategoricalEquivalence (X := ⟨S.family.functor.obj (.mk 1, t), inferInstance⟩)
      (Y := ⟨S.family.functor.obj (.mk 1, t'), inferInstance⟩)
        (ObjectProperty.homMk (monoidFamily.transition S.family.functor g))) :
    ((nerve.edgeMk g).map (SimplexIndex.lastVertex S.base)).IsEquivalence := by
  let e := SimplexIndex.ofULiftEquivalence S.base
  have h := S.isClassifiedBy.isEquivalence_map_toDiagram
    (cardinalPresentableObjects.{w, w + 1} κ) preservesSmallColimits.{w, w + 1}
      S.family.exists_isInitialVertex S.family.isSegalDiagram
      (i := e.inverse.obj (.up t)) (j := e.inverse.obj (.up t'))
      (e.inverse.map (ULift.upFunctor.map g)) hg
  have h₁ := isEquivalence_map_of_quasiInverse (hκ := hκ) (hκ' := hκ')
    (SimplexIndex.lastVertex _ ≫ S.comparison) _ h
  have h₂ : ((nerve.edgeMk (e.inverse.map (ULift.upFunctor.map g))).map
      (SimplexIndex.lastVertex _)).IsEquivalence :=
    (S.isCategoricalEquivalence_comparison.isEquivalence_map_iff _).1
      ((Edge.isEquivalence_iff_of_edge_eq (edge_map_map _ _ _).symm).1 h₁)
  refine (Edge.isEquivalence_uliftEquiv_iff.{w + 2} _).1
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1 h₂)
  refine (Edge.map_edge _ _).trans (Eq.trans ?_ (Edge.uliftEquiv_edge _).symm)
  refine ULift.ext (Eq.trans ?_ (uliftFunctorObjEquiv_down ..).symm)
  exact (lastVertex_down_eq S.base g).trans
    (Edge.map_edge (nerve.edgeMk g) (SimplexIndex.lastVertex S.base)).symm

end SSet

end
