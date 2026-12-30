/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.OperatorRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SequenceEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.QuasiInverse
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration

/-!
# Quasi-inverses of the restriction to full subcategories

We consider the restriction of functors of several variables to distinguished full subcategories,
from the operators on a class `P` of quasicategories which preserve these subcategories to the
operators on a class `P'`. Suppose that every object of `P'` is equivalent to the distinguished full
subcategory of an object of `P`. We show that the restriction has a quasi-inverse over finite
pointed sets. So it is an equivalence of `∞`-operads.

## Main results

* `SSet.OperatorRestriction.exists_quasiInverse`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' w'' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet

namespace OperatorRestriction

variable {ι : Type w'} {ι' : Type w''} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}
  {K' : ι' → SSet.{u}} {P' : SSet.{u} → Prop} [IsColimitClass K P] [IsColimitClass K' P']
  (R : OperatorRestriction K P K' P') (PQ : ObjectProperty QCat.{u}) (W : QCat.FunctorProperty.{u})
  [W.IsMultiplicative] [hL : MultilinearOperators.IsLinearPart K' P' PQ W]

include PQ W hL in
/-- **The quasi-inverse of the restriction.** Suppose that every object of `P'` is equivalent to the
distinguished full subcategory of an object of `P`. Then the restriction of functors of several
variables to these subcategories has a quasi-inverse over finite pointed sets. -/
theorem exists_quasiInverse (hP : ∀ A : QCat.{u}, P' A.obj →
      ∃ (X : SSet.{u}) (_ : (R.sub X : SSet).Quasicategory), P X ∧
      ∃ f : A ⟶ ⟨R.sub X, inferInstance⟩, QCat.IsCategoricalEquivalence f) :
    ∃ (s : SimplicialNerve (MultilinearOperators K' P') ⟶
        SimplicialNerve (WideSubcategory R.preserving))
      (H : Homotopy (𝟙 _) (s ≫ simplicialNerveMap R.restriction)),
      H.h ≫ projection (MultilinearOperators.toFinPointed K' P') =
        fst _ _ ≫ projection (MultilinearOperators.toFinPointed K' P') ∧
      ∀ y, (H.component y).IsEquivalence := by
  have : InnerFibration (projection (MultilinearOperators.toFinPointed K' P')) := inferInstance
  refine exists_quasiInverse_over _ (simplicialNerveMap R.restriction)
    (fun n t b w ↦ exists_lift_boundary R.restriction R.rlp_restrictMap w) fun y ↦ ?_
  obtain ⟨⟨m, A, hA⟩, rfl⟩ := (vertexEquiv _).symm.surjective y
  have hq (i) : (A i).Quasicategory := IsColimitClass.quasicategory K' (hA i)
  choose X _ hX f hf using fun i ↦ hP ⟨A i, inferInstance⟩ (hA i)
  have hA' (i) : PQ ⟨A i, inferInstance⟩ := (hL.exists_prop (hA i)).choose_spec
  have hB' (i) : PQ ⟨R.sub (X i), inferInstance⟩ := (hL.exists_prop (R.prop (hX i))).choose_spec
  obtain ⟨g, hg, hg', -⟩ := MultilinearOperators.exists_edge_isEquivalence (K := K') (P := P')
    (PQ := PQ) (W := W) hA' hB' f hf
  let Z : WideSubcategory R.preserving := ⟨⟨m, X, hX⟩⟩
  have hZ : (simplicialNerveMap R.restriction).app _ ((vertexEquiv _).symm Z) =
    (vertexEquiv _).symm (R.subSequence Z.obj) := simplicialNerveMap_app_vertexEquiv_symm _ _
  refine ⟨(vertexEquiv _).symm Z, (edgeMk g).ofEq rfl hZ.symm,
    (Edge.isEquivalence_ofEq_iff _ _).2 hg, ?_⟩
  refine (congrArg _ (Edge.ofEq_edge _ _ _)).trans
    ((projection_app_edgeMk_edge (MultilinearOperators.toFinPointed K' P') g).trans ?_)
  have h₁ : (MultilinearOperators.toFinPointed K' P').map g = 𝟙 (FinPointed.mk m.len) :=
    congrArg (fun α : m ⟶ m ↦ (FinPointed.Hom.mk α.toFun α.map_zero :
      FinPointed.mk.{u + 1} m.len ⟶ .mk m.len)) hg'
  refine (congrArg (fun α ↦ (nerve.edgeMk α).edge) h₁).trans ?_
  refine Eq.trans ?_ (congrArg _ (projection_app_vertexEquiv_symm
    (MultilinearOperators.toFinPointed K' P') (⟨m, A, hA⟩ : MultilinearOperators K' P')).symm)
  exact (congrArg Edge.edge (nerve.edgeMk_id _)).trans (Edge.id_edge _)

end OperatorRestriction

end SSet
