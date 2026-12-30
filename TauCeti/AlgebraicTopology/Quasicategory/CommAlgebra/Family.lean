/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra

/-!
# Equivalences of families of commutative algebras

An edge of the `∞`-category of commutative algebras is an equivalence if it is one on underlying
objects. We state this for the edges of a functor from the nerve of a category, in terms of the
corresponding diagram on the product with the category of finite pointed sets.

## Main results

* `SSet.commAlgebras.isEquivalence_map_of_toDiagram`

## References

* J. Lurie, *Higher Algebra*, Lemma 3.2.2.6.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad
open scoped Prod

namespace SSet.commAlgebras

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {T : Type u} [SmallCategory T]

private lemma toDiagram_eq (Φ : nerve T ⟶ commAlgebras q) :
    toDiagram Φ = (nerve.prodIso _ _).hom ≫ nerve FinPointed.{u} ◁ Φ ≫
      moduleFamily.univAlgebra q :=
  (toDiagram_def Φ).trans <| congrArg ((nerve.prodIso _ _).hom ≫ ·)
    (ihomOver.homEquiv_comp_coe Φ (commAlgebras q).ι)

/-- An edge of the `∞`-category of commutative algebras in the image of the nerve of a category is
an equivalence if it is one on underlying objects. -/
theorem isEquivalence_map_of_toDiagram [SymmetricMonoidal q] {Φ : nerve T ⟶ commAlgebras q}
    {t t' : T} (f : t ⟶ t') (h : ((nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1) ×ₘ f)).map
      (toDiagram Φ)).IsEquivalence) : ((nerve.edgeMk f).map Φ).IsEquivalence := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have h₁ := algebraFunctors.isEquivalence_of_evalAt_one
    (((nerve.edgeMk f).map Φ).map (commAlgebrasIso q).hom)
      ((Edge.isEquivalence_iff_of_edge_eq ?_).1 h)
  · have h₂ := h₁.map (commAlgebrasIso q).inv
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h₂
    exact congrArg (fun k ↦ k.app _ ((nerve.edgeMk f).map Φ).edge) (commAlgebrasIso q).hom_inv_id
  · rw [toDiagram_eq]
    refine Eq.trans ?_ (congrArg (fun k ↦ k.app _ (nerve.edgeMk f).edge) (show
      Φ ≫ toAlgebraFunctors q ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q algebraShape
        (FinPointed.mk 1).vertex = lift (const (FinPointed.mk 1).vertex) (𝟙 _) ≫
          nerve FinPointed.{u} ◁ Φ ≫ moduleFamily.univAlgebra q from ?_)).symm
    · refine (Edge.map_edge _ _).trans ?_
      exact congrArg ((nerve FinPointed.{u} ◁ Φ ≫ moduleFamily.univAlgebra q).app _)
        (Prod.ext
          ((congrArg (fun k ↦ k.app _ (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1) ×ₘ f)).edge)
            (nerve.prodIso_hom_fst _ _)).trans ((Edge.map_edge _ _).symm.trans
              ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap (CategoryTheory.Prod.fst _ _)
                (𝟙 (FinPointed.mk.{u} 1) ×ₘ f))).trans ((Edge.ofEq_edge _ _ _).trans
                  ((congrArg Edge.edge (nerve.edgeMk_id (FinPointed.mk.{u} 1))).trans
                    (const_app_one _ (nerve.edgeMk f).edge).symm)))))
          ((congrArg (fun k ↦ k.app _ (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1) ×ₘ f)).edge)
            (nerve.prodIso_hom_snd _ _)).trans ((Edge.map_edge _ _).symm.trans
              ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap (CategoryTheory.Prod.snd _ _)
                (𝟙 (FinPointed.mk.{u} 1) ×ₘ f))).trans (Edge.ofEq_edge _ _ _)))))
    · rw [← whiskerLeft_toAlgebraFunctors_ev, ← Category.assoc (toAlgebraFunctors q),
        ← Category.assoc Φ, ihomFamily.comp_evalAt, ← whiskerLeft_comp_assoc,
        lift_whiskerLeft_assoc, Category.id_comp]
end SSet.commAlgebras
end
