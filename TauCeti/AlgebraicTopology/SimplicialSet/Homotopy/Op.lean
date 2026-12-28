/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Op.Faces

/-!
# Opposites of composites of simplicial homotopies

Reversing a simplicial homotopy (`SSet.Homotopy.op`) commutes with precomposition and
postcomposition. A two-simplex of maps `A ⊗ Δ[2] ⟶ B` exhibits one homotopy as a composite of two
others, and passing to opposites exchanges the two homotopies being composed.

## Main results

* `SSet.Homotopy.op_precomp`, `SSet.Homotopy.op_postcomp`: reversal commutes with composition of a
  homotopy with a map.
* `SSet.Homotopy.exists_triangle_op`, `SSet.Homotopy.exists_triangle_id_op`: two-simplices of
  homotopies on opposite simplicial sets.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open scoped Simplicial

universe w

namespace SSet

namespace Homotopy

variable {X Y E : SSet.{w}} {f g : X ⟶ Y}

/-- Reversing a homotopy commutes with precomposition. -/
@[simp]
lemma op_precomp (H : Homotopy f g) (k : E ⟶ X) :
    (H.precomp k).op = H.op.precomp (opFunctor.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [op_h, precomp_h, precomp_h, op_h, opFunctor.map_comp, opFunctor_map_whiskerRight]
  -- The composites pass through `(X ⊗ Δ[1]).op`, which is by definition `X.op ⊗ Δ[1].op`.
  exact (whisker_exchange_assoc (opFunctor.map k) (stdSimplex.opIso ⦋1⦌).inv
    (opFunctor.map H.h)).symm

/-- Reversing a homotopy commutes with postcomposition. -/
@[simp]
lemma op_postcomp (H : Homotopy f g) (k : Y ⟶ E) :
    (H.postcomp k).op = H.op.postcomp (opFunctor.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [op_h, postcomp_h, postcomp_h, op_h, opFunctor.map_comp]
  -- The composites pass through `(X ⊗ Δ[1]).op`, which is by definition `X.op ⊗ Δ[1].op`.
  exact (Category.assoc _ _ _).symm

variable {A B : SSet.{w}} {f g : A ⟶ B}

/-- The faces of the opposite of a family of two-simplices. -/
private lemma whiskerLeft_δ_comp_op (T : A ⊗ Δ[2] ⟶ B) (i : Fin 3) :
    A.op ◁ stdSimplex.δ i ≫ A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T =
      A.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (A ◁ stdSimplex.δ i.rev ≫ T) := by
  rw [opFunctor.map_comp, opFunctor_map_whiskerLeft]
  -- The composites pass through `(A ⊗ Δ[2]).op`, which is by definition `A.op ⊗ Δ[2].op`.
  erw [← whiskerLeft_comp_assoc, stdSimplex.δ_comp_opIso_inv, whiskerLeft_comp_assoc]

/-- Passing to opposite simplicial sets reverses the two-simplex witnessing a composition
of natural transformations. -/
lemma exists_triangle_op {k : A ⟶ B} (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k)
    (h : ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = N.h) :
    ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T = N.op.h := by
  obtain ⟨T, h₂, h₀, h₁⟩ := h
  have hface := whiskerLeft_δ_comp_op T
  refine ⟨A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T, ?_, ?_, ?_⟩
  · rw [hface, show (2 : Fin 3).rev = 0 from rfl, h₀, op_h]
  · rw [hface, show (0 : Fin 3).rev = 2 from rfl, h₂, op_h]
  · rw [hface, show (1 : Fin 3).rev = 1 from rfl, h₁, op_h]

/-- Every homotopy between opposite maps is the opposite of a homotopy. -/
lemma op_surjective : Function.Surjective (Homotopy.op (f := f) (g := g)) := by
  intro K
  -- The cylinder on `A.op` is by definition the opposite of the cylinder on `A`, up to `opIso`.
  let h : A ⊗ Δ[1] ⟶ B := opFunctor.preimage (A.op ◁ (stdSimplex.opIso ⦋1⦌).hom ≫ K.h)
  have hh : A.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map h = K.h := by
    refine (congrArg (A.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ ·) (opFunctor.map_preimage _)).trans ?_
    exact whiskerLeft_inv_hom_assoc _ _ _
  refine ⟨.mk' h (opFunctor.map_injective ?_) (opFunctor.map_injective ?_), ?_⟩
  · refine (opFunctor.map_comp _ _).trans ((congrArg (· ≫ opFunctor.map h)
      (lift_const_comp_opIso_inv A 1).symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans K.h₁)
  · refine (opFunctor.map_comp _ _).trans ((congrArg (· ≫ opFunctor.map h)
      (lift_const_comp_opIso_inv A 0).symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans K.h₀)
  · apply RelativeMorphism.Homotopy.ext
    rw [op_h]
    exact hh

/-- A two-simplex witnessing a composition of the opposite natural transformations gives one for the
original natural transformations. -/
lemma exists_triangle_of_op {k : A ⟶ B} (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k)
    (h : ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T = N.op.h) :
    ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = N.h := by
  obtain ⟨T', h₂, h₀, h₁⟩ := h
  let T : A ⊗ Δ[2] ⟶ B := opFunctor.preimage (A.op ◁ (stdSimplex.opIso ⦋2⦌).hom ≫ T')
  have hT : A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T = T' := by
    refine (congrArg (A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ ·) (opFunctor.map_preimage _)).trans ?_
    exact whiskerLeft_inv_hom_assoc _ _ _
  have hface {u v : A ⟶ B} (M : Homotopy u v) (i : Fin 3)
      (hM : A.op ◁ stdSimplex.δ i ≫ T' = M.op.h) : A ◁ stdSimplex.δ i.rev ≫ T = M.h := by
    exact opFunctor.map_injective ((cancel_epi (A.op ◁ (stdSimplex.opIso ⦋1⦌).inv)).1
      ((whiskerLeft_δ_comp_op T i).symm.trans
        ((congrArg (A.op ◁ stdSimplex.δ i ≫ ·) hT).trans (hM.trans (op_h M)))))
  exact ⟨T, hface H 0 h₀, hface J 2 h₂, hface N 1 h₁⟩

/-- On passing to opposites, a two-simplex with constant long side has constant long side
and its two short sides exchange roles. -/
lemma exists_triangle_id_op (H : Homotopy f g) (J : Homotopy g f)
    (h : ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = fst A Δ[1] ≫ f) :
    ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T =
        fst A.op Δ[1] ≫ opFunctor.map f := by
  -- The constant homotopy at `f`, whose cylinder map is `fst A Δ[1] ≫ f` by definition.
  let N : Homotopy f f := RelativeMorphism.Homotopy.refl (RelativeMorphism.botEquiv.symm f)
  obtain ⟨T, h₂, h₀, h₁⟩ := exists_triangle_op H J N h
  refine ⟨T, h₂, h₀, h₁.trans ?_⟩
  rw [op_h, RelativeMorphism.Homotopy.refl_h, opFunctor.map_comp, opFunctor_map_fst]
  -- The composites pass through `(A ⊗ Δ[1]).op`, which is by definition `A.op ⊗ Δ[1].op`.
  exact whiskerLeft_fst_assoc _ _ _

end Homotopy

end SSet
