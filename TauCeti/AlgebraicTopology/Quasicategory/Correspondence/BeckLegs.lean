/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.VerticalEdges
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Detecting the markings by the two legs

In an arbitrary diagram of correspondences, inverting the vertical edges
is equivalent to all left legs being equivalences. Dually the horizontal
edges detect equivalences on the right.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {X C : SSet.{u}} {E : Set (C _⦋1⦌)}

lemma sigma_two_mem_horizontal (t : X _⦋2⦌) :
    X.σ 2 t ∈ horizontalEdges X := by
  refine ⟨⦋2⦌, t, SimplexCategory.δ 2, 2, by decide, ?_⟩
  have h := diagram_chain (𝟙 (twistedArrow.obj X)) t (m := ⦋1⦌) (SimplexCategory.σ 2)
  erw [diagram, Category.comp_id, NatTrans.id_app, ConcreteCategory.id_apply] at h
  rw [yonedaEquiv_comp]
  refine Eq.trans ?_ h
  apply congrArg ((spanAnima.run t).app _)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

lemma sigma_zero_mem_vertical (t : X _⦋2⦌) :
    X.σ 0 t ∈ verticalEdges X := by
  have h := sigma_two_mem_horizontal (X := X.op) (opObjEquiv.symm t)
  have hr : SimplexCategory.rev.map (SimplexCategory.σ (n := 2) 2) = SimplexCategory.σ 0 := by
    ext i : 3
    fin_cases i <;> rfl
  change (twistedArrowOpIso X).inv.app (op ⦋1⦌) (X.map (SimplexCategory.σ 0).op t) ∈
    horizontalEdges X.op
  rw [← hr]
  exact h

lemma toTwistedArrow_sigma_two (p : X ⟶ corr C E) (t : X _⦋2⦌) :
    (toTwistedArrow p).app (op ⦋1⦌) (X.σ 2 t) =
      (square.edgeFst (pullback (p.app _ t)) 0).edge := by
  refine (eval_chain p t (m := ⦋1⦌) (SimplexCategory.σ 2)).trans ?_
  rw [square.edgeFst_edge, pullback, ← Category.assoc, yonedaEquiv_comp]
  apply congrArg ((p.app _ t).val.app _)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

lemma toTwistedArrow_fstLeg (p : X ⟶ corr C E) (x : X _⦋1⦌) :
    (toTwistedArrow p).app (op ⦋1⦌) (X.σ 0 (X.σ 0 x)) = fstLeg (p.app _ x) := by
  have h := diagram_chain (toTwistedArrow p) x (m := ⦋1⦌)
    (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0)
  erw [diagram_toTwistedArrow, op_comp, X.map_comp, ConcreteCategory.comp_apply] at h
  rw [fstLeg, yonedaEquiv_comp]
  refine h.symm.trans ?_
  apply congrArg ((p.app _ x).val.app _)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

lemma toTwistedArrow_sndLeg (p : X ⟶ corr C E) (x : X _⦋1⦌) :
    (toTwistedArrow p).app (op ⦋1⦌) (X.σ 2 (X.σ 1 x)) = sndLeg (p.app _ x) := by
  have h := diagram_chain (toTwistedArrow p) x (m := ⦋1⦌)
    (SimplexCategory.σ 2 ≫ SimplexCategory.σ 1)
  erw [diagram_toTwistedArrow, op_comp, X.map_comp, ConcreteCategory.comp_apply] at h
  rw [sndLeg, yonedaEquiv_comp]
  refine h.symm.trans ?_
  apply congrArg ((p.app _ x).val.app _)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

variable [Quasicategory C]

theorem inverts_verticalEdges_iff_fstLeg (p : X ⟶ corr C E) :
    Inverts (verticalEdges X) (toTwistedArrow p) ↔
      ∀ w : X _⦋1⦌, (Edge.mk' (fstLeg (p.app _ w))).IsEquivalence := by
  refine ⟨fun h w ↦ ?_, inverts_verticalEdges_of_fstLeg p⟩
  rw [← toTwistedArrow_fstLeg]
  exact h _ (sigma_zero_mem_vertical _)

theorem inverts_horizontalEdges_iff_sndLeg (p : X ⟶ corr C E) :
    Inverts (horizontalEdges X) (toTwistedArrow p) ↔
      ∀ w : X _⦋1⦌, (Edge.mk' (sndLeg (p.app _ w))).IsEquivalence := by
  constructor
  · intro h w
    rw [← toTwistedArrow_sndLeg]
    exact h _ (sigma_two_mem_horizontal _)
  · intro hp w hw
    obtain ⟨t, ht⟩ := exists_sigma_two_of_horizontal hw
    subst w
    rw [toTwistedArrow_sigma_two, Edge.isEquivalence_mk'_edge_iff]
    refine (square.isPullbackSquare_iff_isEquivalence_edgeFst ?_).mp (isPullbackSquare _)
    rw [← Edge.isEquivalence_mk'_edge_iff, edgeFst_one]
    have h := hp (X.δ 2 t)
    rw [show p.app _ (X.δ 2 t) = (corr C E).δ 2 (p.app _ t) from
      p.naturality_apply (SimplexCategory.δ 2).op t] at h
    exact h

end SSet.corr
