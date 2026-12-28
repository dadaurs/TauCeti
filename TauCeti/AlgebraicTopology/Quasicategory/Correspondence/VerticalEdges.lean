/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckLocalization
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanTransport
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Composition

/-!
# Vertical edges and the left legs of correspondences

A horizontal edge in the twisted arrows is a three-simplex with repeated
last vertex, and a vertical edge has repeated first vertex. In a diagram of
correspondences the image of the latter edge is the pullback of a left leg.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

variable {X C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}

private lemma horizontal_chain (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (ha : a.toOrderHom 1 ≤ j) :
    ∃ b : ⦋2⦌ ⟶ n, yonedaEquiv (horizontal.{u} a j ha) =
      Double.chain (m := ⦋1⦌) (SimplexCategory.σ 2 ≫ b) := by
  let f := Double.chainEquiv.symm (yonedaEquiv (horizontal.{u} a j ha))
  refine ⟨SimplexCategory.δ 3 ≫ f, ?_⟩
  have e : SimplexCategory.σ 2 ≫ SimplexCategory.δ 3 ≫ f = f := by
    ext i : 3
    fin_cases i <;> rfl
  erw [e]
  exact (Double.chainEquiv.apply_symm_apply _).symm

lemma exists_sigma_two_of_horizontal {w : (twistedArrow.obj X) _⦋1⦌}
    (h : w ∈ horizontalEdges X) : ∃ t : X _⦋2⦌, X.σ 2 t = w := by
  obtain ⟨n, x, a, j, ha, rfl⟩ := h
  obtain ⟨b, hb⟩ := horizontal_chain.{u} a j ha
  refine ⟨X.map b.op x, ?_⟩
  rw [yonedaEquiv_comp, hb]
  have e := diagram_chain (𝟙 (twistedArrow.obj X)) x
    (m := ⦋1⦌) (SimplexCategory.σ 2 ≫ b)
  erw [diagram, Category.comp_id, NatTrans.id_app, ConcreteCategory.id_apply, op_comp,
    X.map_comp] at e
  exact e.symm

lemma exists_sigma_zero_of_vertical {w : (twistedArrow.obj X) _⦋1⦌}
    (h : w ∈ verticalEdges X) : ∃ t : X _⦋2⦌, X.σ 0 t = w := by
  obtain ⟨s, hs⟩ := exists_sigma_two_of_horizontal
    (X := X.op) (w := (twistedArrowOpIso X).inv.app _ w) h
  refine ⟨opObjEquiv s, ?_⟩
  have hr : SimplexCategory.rev.map (SimplexCategory.σ (n := 2) 2) = SimplexCategory.σ 0 := by
    ext i : 3
    fin_cases i <;> rfl
  change X.map (SimplexCategory.σ 0).op (opObjEquiv s) = _
  rw [← hr]
  exact congrArg opObjEquiv hs

lemma toTwistedArrow_sigma_zero (p : X ⟶ corr C E) (t : X _⦋2⦌) :
    (toTwistedArrow p).app (op ⦋1⦌) (X.σ 0 t) =
      (square.edgeSnd (pullback (p.app _ t)) 0).edge := by
  refine (eval_chain p t (m := ⦋1⦌) (SimplexCategory.σ 0)).trans ?_
  rw [square.edgeSnd_edge, pullback, ← Category.assoc, yonedaEquiv_comp]
  apply congrArg ((p.app _ t).val.app _)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

lemma inverts_verticalEdges_of_fstLeg [Quasicategory C] (p : X ⟶ corr C E)
    (hp : ∀ w : X _⦋1⦌, (Edge.mk' (fstLeg (p.app _ w))).IsEquivalence) :
    Inverts (verticalEdges X) (toTwistedArrow p) := by
  intro w hw
  obtain ⟨t, ht⟩ := exists_sigma_zero_of_vertical hw
  subst w
  rw [toTwistedArrow_sigma_zero, Edge.isEquivalence_mk'_edge_iff]
  apply (spanAnima.cartesian_flip _).mp (isPullbackSquare _)
  rw [← Edge.isEquivalence_mk'_edge_iff, edgeSnd_one]
  have h := hp (X.δ 0 t)
  rw [show p.app _ (X.δ 0 t) = (corr C E).δ 0 (p.app _ t) from
    p.naturality_apply (SimplexCategory.δ 0).op t] at h
  exact h

end SSet.corr
