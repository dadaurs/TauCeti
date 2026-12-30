/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Family
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Families of functor quasicategories over a base

Let `q : X ⟶ B` be an inner fibration and `f : K × Z ⟶ B` a family of diagrams with parameters in a
quasicategory `Z`. The simplicial set `SSet.ihomFamily q f` of pairs of a parameter `z` and a
functor `K ⟶ X` over `f z` is a quasicategory with an inner fibration to `Z`, and its equivalences
are detected on parameters and by the evaluations at the vertices of `K`.

## Main results

* `SSet.ihomFamily.isEquivalence_iff`: detection of equivalences.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet.ihomFamily

variable {X B K Z : SSet.{u}} (q : X ⟶ B) (f : K ⊗ Z ⟶ B)

instance innerFibration_π [InnerFibration q] : InnerFibration (π q f) :=
  InnerFibration.of_isPullback (isPullback q f)

instance quasicategory [InnerFibration q] [Z.Quasicategory] : (ihomFamily q f).Quasicategory :=
  quasicategory_of_innerFibration (π q f)

/-- Evaluation at a vertex of the shape. -/
noncomputable def evalAt (x : K _⦋0⦌) : ihomFamily q f ⟶ X :=
  CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ ev q f

lemma evalAt_eq (x : K _⦋0⦌) :
    evalAt q f x = CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ ev q f :=
  (rfl)

variable {q f} in
@[reassoc]
lemma comp_evalAt {W : SSet.{u}} (g : W ⟶ ihomFamily q f) (x : K _⦋0⦌) :
    g ≫ evalAt q f x = CartesianMonoidalCategory.lift (const x) g ≫ ev q f := by
  rw [evalAt, comp_lift_assoc, comp_const, Category.comp_id]

lemma toIhom_evalAt (x : K _⦋0⦌) : toIhom q f ≫ SSet.evalAt x X = evalAt q f x := by
  have h : curry (ev q f) = toIhom q f := by
    rw [curry_eq_iff, ← Category.id_comp (toIhom q f), uncurry_comp_toIhom,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [evalAt, ← curry_evalAt, h]

variable {q f}

/-- An edge of a family of functor quasicategories is an equivalence if and only if its
image in the parameters and its values at the vertices of the shape are equivalences. -/
theorem isEquivalence_iff [InnerFibration q] [X.Quasicategory] [B.Quasicategory] [Z.Quasicategory]
    {x y : (ihomFamily q f) _⦋0⦌} (e : Edge x y) :
    e.IsEquivalence ↔ (e.map (π q f)).IsEquivalence ∧
      ∀ k : K _⦋0⦌, (e.map (evalAt q f k)).IsEquivalence := by
  refine ⟨fun h ↦ ⟨h.map _, fun k ↦ h.map _⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map e (π q f)).2
    ⟨.of_isPullback (isPullback q f) (Edge.IsEquivalence.isCoCartesian ?_ _), h⟩
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro k
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h' k)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (toIhom_evalAt q f k) _) _).symm

end SSet.ihomFamily
