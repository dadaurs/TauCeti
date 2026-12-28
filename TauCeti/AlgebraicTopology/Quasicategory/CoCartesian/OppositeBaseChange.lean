/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PushforwardHypotheses

/-!
# Left adjoints of pullback functors by passage to opposites

Let `p : X ⟶ S` be a Cartesian fibration, with pullback functors `f^* : X_b ⟶ X_a` for `f : a ⟶ b`.
The opposite of `p` is a coCartesian fibration whose fibres are the opposites of those of `p`. A
left adjoint of `f^*` is a right adjoint of its opposite, so the results on right adjoints of
pullback functors in `TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackBaseChange` apply
to left adjoints as well.

## Main results

* `SSet.pushforwardPreservesCartesian_of_op`: base change for the left adjoints of `p` follows from
  base change for the right adjoints of its opposite.
* `SSet.HasExceptionalPushforward.of_op`: the hypotheses on left adjoints for `p`, from those on
  right adjoints for its opposite.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S} [CartesianFibration p]

omit [CartesianFibration p] in
/-- Passage to the opposite square is natural. -/
lemma opSquare_comp (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    opSquare σ ≫ opFunctor.map p = opSquare (σ ≫ p) := by
  rw [opSquare_eq, opSquare_eq, Functor.map_comp, Category.assoc]

/-- Base change for the left adjoints of the pullback functors of `p` follows from base change for
the right adjoints of the pullback functors of the opposite of `p`. -/
theorem pushforwardPreservesCartesian_of_op [Quasicategory S] {b : Δ[1] ⊗ Δ[1] ⟶ S}
    (h : PushforwardPreservesCartesian (opFunctor.map p) ((β_ _ _).hom ≫ opSquare b)) :
    PushforwardPreservesCartesian p b := by
  intro σ hσ hc hc₀
  have : InnerFibration (opFunctor.map p) := inferInstance
  let ρ := (β_ _ _).hom ≫ opSquare σ
  have h₁ (i : Fin 2) : (square.edgeSnd ρ i).IsCartesian (opFunctor.map p) := by
    refine ((Edge.isCoCartesian_iff_isCartesian_opEquiv _ _).1 (hc i.rev)).of_edge_eq ?_
    rw [Edge.opEquiv_edge, square.edgeSnd_flip_edge, edgeFst_opSquare_edge]
  have h₂ : (square.edgeFst ρ 1).IsCoCartesian (opFunctor.map p) := by
    refine ((Edge.isCartesian_iff_isCoCartesian_opEquiv _ _).1 hc₀).of_edge_eq ?_
    rw [Edge.opEquiv_edge, square.edgeFst_flip_edge, edgeSnd_opSquare_edge]
    rfl
  have := h.isCoCartesian_edgeFst_zero (σ := ρ)
    (by rw [Category.assoc, opSquare_comp, hσ]) ?_ h₁ h₂
  · refine (Edge.isCartesian_iff_isCoCartesian_opEquiv _ _).2 (this.of_edge_eq ?_)
    rw [Edge.opEquiv_edge, square.edgeFst_flip_edge, edgeSnd_opSquare_edge]
    rfl
  · obtain ⟨z, g, hg, hg'⟩ := CoCartesianFibration.exists_isCoCartesian_lift
      (p := opFunctor.map p) ((square.edgeFst ρ 0).map (opFunctor.map p))
    exact ⟨z, g, hg, hg'⟩

/-- If the pullback functors of the opposite of `p` along the edges in `I` have right adjoints which
satisfy base change, then the pullback functors of `p` along the edges in `I` have left adjoints
which satisfy base change. -/
theorem HasExceptionalPushforward.of_op [Quasicategory S] {I : Set (S _⦋1⦌)}
    (h : ∀ f ∈ I, HasCartesianLifts (opFunctor.map p) (opObjEquiv.symm f))
    (h' : ∀ f ∈ I, ∀ g, S.δ 0 f = S.δ 0 g → SatisfiesPullbackBaseChange (opFunctor.map p) f g) :
    HasExceptionalPushforward p I where
  exists_isCoCartesian_lift {c d} e he x hx := by
    obtain ⟨y, g, hg, hge⟩ := hasCartesianLifts_iff.1 (h _ he) (X.opObjEquiv.symm x)
      ((congrArg S.opObjEquiv.symm (hx.trans e.src_eq.symm)).trans (by simp))
    refine ⟨X.opObjEquiv y, Edge.opEquiv.symm g, ?_, ?_⟩
    · refine (congrArg (p.app _) (Edge.opEquiv_symm_edge g)).trans ?_
      exact S.opObjEquiv.symm.injective hge
    · exact (Edge.isCoCartesian_opEquiv_symm_iff (x := x) (y := X.opObjEquiv y) g p).2 hg
  baseChange {σ} hσ hf := pushforwardPreservesCartesian_of_op
    ((h' _ hf (square.edgeSnd σ 1).edge
      (by rw [(square.edgeSnd σ 1).tgt_eq,
        (square.edgeFst σ 1).tgt_eq])).pushforwardPreservesCartesian
        hσ rfl rfl)

end SSet
