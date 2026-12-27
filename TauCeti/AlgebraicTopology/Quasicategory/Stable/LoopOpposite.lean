/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.FiberFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Staircase
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op

/-!
# Looping is an equivalence in a stable quasicategory

In a stable quasicategory `C` a loop square is a pushout square as well, so it exhibits its vertex
`(1, 1)` as a suspension of its vertex `(0, 0)`. Hence its opposite is a loop square in `Cᵒᵖ`, and
the functor taking a loop square to its vertex `(0, 0)` has the same properties as the functor
taking a loop square to its vertex `(1, 1)`: it is a trivial fibration.

## Main results

* `SSet.IsStable.isLoopSq_opSquare_iff`: the opposite of a loop square is a loop square.
* `SSet.loopSquares.rlp_loop`: in a stable quasicategory, taking a loop square to its vertex
  `(0, 0)` is a trivial fibration.
* `SSet.loopSquares.isCatEquiv_loop`: looping is an equivalence of a stable quasicategory.

## References

* J. Lurie, *Higher Algebra*, Section 1.1.2 and Corollary 1.4.2.27.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite MorphismProperty

namespace SSet

variable {A C Z : SSet.{u}}

/-- The opposite of a square. -/
noncomputable def opSquare (σ : Δ[1] ⊗ Δ[1] ⟶ C) : Δ[1] ⊗ Δ[1] ⟶ C.op :=
  (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ

private lemma opIso_inv_app_pt (a b : Fin 2) :
    (prodStdSimplex.opIso 1 1).inv.app (op ⦋0⦌) (square.pt a b) =
      opObjEquiv.symm (square.pt.{u} a.rev b.rev) := by
  have h : (prodStdSimplex.opIso 1 1).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (square.pt.{u} a.rev b.rev)) = square.pt a b := by
    rw [prodStdSimplex.opIso_hom_app_apply]
    refine Prod.ext ?_ ?_ <;> refine stdSimplex.ext _ _ fun t ↦ ?_ <;> fin_cases t <;>
      fin_cases a <;> fin_cases b <;> rfl
  rw [← h, ← NatTrans.comp_app_apply, Iso.hom_inv_id]
  rfl

/-- The vertices of the opposite of a square. -/
lemma vertex_opSquare (σ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
    square.vertex (opSquare σ) a b = opObjEquiv.symm (square.vertex σ a.rev b.rev) := by
  have h {D : SSet.{u}} (τ : Δ[1] ⊗ Δ[1] ⟶ D) (a b : Fin 2) :
      square.vertex τ a b = τ.app _ (square.pt a b) := by
    rw [square.vertex_def, yonedaEquiv_comp, square.yonedaEquiv_lift_δ_δ]
  rw [h, h]
  exact congrArg ((opFunctor.map σ).app (op ⦋0⦌)) (opIso_inv_app_pt a b)

/-- The zero vertices of the opposite are the zero vertices. -/
lemma isZeroVertex_op_iff (x : C _⦋0⦌) :
    C.op.IsZeroVertex (opObjEquiv.symm x) ↔ C.IsZeroVertex x := by
  rw [isZeroVertex_iff, isZeroVertex_iff, isInitialVertex_op_iff,
    ← isInitialVertex_iff_isTerminalVertex_op, and_comm]

lemma HasZeroVertex.op (h : C.HasZeroVertex) : C.op.HasZeroVertex := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h
  exact hasZeroVertex_iff.2 ⟨_, (isZeroVertex_op_iff o).2 ho⟩

variable [Quasicategory C] [C.IsStable]

namespace IsStable

/-- In a stable quasicategory the opposite of a square is a loop square exactly when the square
is one. -/
lemma isLoopSq_opSquare_iff (σ : Δ[1] ⊗ Δ[1] ⟶ C) : IsLoopSq (opSquare σ) ↔ IsLoopSq σ := by
  have h : IsPullbackSquare (opSquare σ) ↔ IsPullbackSquare σ :=
    (square.isPushoutSquare_iff_isPullbackSquare_op σ).symm.trans
      (isPullbackSquare_iff_isPushoutSquare σ).symm
  have h' (a b) : C.op.IsZeroVertex (square.vertex (opSquare σ) a b) ↔
      C.IsZeroVertex (square.vertex σ a.rev b.rev) := by
    rw [vertex_opSquare, isZeroVertex_op_iff]
  exact ⟨fun H ↦ ⟨⟨(h' 1 0).1 H.isZeroVertex', h.1 H.isPullbackSquare⟩, (h' 0 1).1 H.isZeroVertex⟩,
    fun H ↦ ⟨⟨(h' 0 1).2 H.isZeroVertex', h.2 H.isPullbackSquare⟩, (h' 1 0).2 H.isZeroVertex⟩⟩

/-- The opposite of a stable quasicategory has pullbacks. -/
lemma exists_isLimit_op (p : (Λ[2, 2] : SSet.{u}) ⟶ C.op) : ∃ c, slice.IsLimit p c := by
  let e := horn.opIso.{u} 2 0
  let r := opFunctor.preimage (e.hom ≫ p)
  have h := (coslice.exists_isColimit_iff_exists_isLimit_op r).1 (exists_isColimit r)
  have hr : opFunctor.map r = e.hom ≫ p := Functor.map_preimage _ _
  rw [hr] at h
  exact (slice.exists_isLimit_iff_of_isIso (p := p) (q := e.hom ≫ p) e.hom (𝟙 C.op) (by simp)).1 h

end IsStable

omit [Quasicategory C] [C.IsStable] in
variable (C) in
/-- Taking the opposite of squares, as an isomorphism. -/
private noncomputable def opSquareIso :
    ((ihom (Δ[1] ⊗ Δ[1])).obj C).op ≅ (ihom (Δ[1] ⊗ Δ[1])).obj C.op :=
  ihomOpIso _ C ≪≫
    { hom := (pre (prodStdSimplex.opIso.{u} 1 1).inv).app C.op
      inv := (pre (prodStdSimplex.opIso.{u} 1 1).hom).app C.op
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app] }

omit [Quasicategory C] [C.IsStable] in
private lemma ihomObj₀Equiv_opSquareIso (x : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((opSquareIso C).hom.app _ (opObjEquiv.symm x)) =
      opSquare (ihomObj₀Equiv _ C x) := by
  obtain ⟨σ, rfl⟩ := (ihomObj₀Equiv _ C).symm.surjective x
  rw [Equiv.apply_symm_apply, opSquareIso, Iso.trans_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ihomOpIso_hom_app_ihomObj₀Equiv_symm,
    pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, opSquare]

omit [Quasicategory C] [C.IsStable] in
private lemma opSquareIso_evalAt (a b : Fin 2) :
    (opSquareIso C).hom ≫ evalAt (square.pt a b) C.op =
      opFunctor.map (evalAt (square.pt a.rev b.rev) C) := by
  rw [opSquareIso, Iso.trans_hom, Category.assoc, pre_app_comp_evalAt,
    opIso_inv_app_pt, ihomOpIso_hom_comp_evalAt]

/-- **Families of loop squares extend**, with a prescribed family of vertices `(0, 0)`, in a
stable quasicategory. -/
theorem IsStable.exists_extension_of_isLoopSq (i : A ⟶ Z) [Mono i]
    (t : A ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C) (y : Z ⟶ C)
    (hy : t ≫ evalAt (square.pt 0 0) C = i ≫ y)
    (ht : ∀ a : A _⦋0⦌, IsLoopSq (ihomObj₀Equiv _ C (t.app _ a))) :
    ∃ l : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C, i ≫ l = t ∧ l ≫ evalAt (square.pt 0 0) C = y ∧
      ∀ z : Z _⦋0⦌, IsLoopSq (ihomObj₀Equiv _ C (l.app _ z)) := by
  have hev := opSquareIso_evalAt (C := C) 1 1
  obtain ⟨l', h₁, h₂, h₃⟩ := SSet.exists_extension_of_isLoopSq (opFunctor.map i)
    (IsStable.hasZeroVertex (X := C)).op IsStable.exists_isLimit_op
    (opFunctor.map t ≫ (opSquareIso C).hom) (opFunctor.map y) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hev).trans ?_)
      exact (Functor.map_comp _ _ _).symm.trans ((congrArg opFunctor.map hy).trans
        (Functor.map_comp _ _ _))) fun a ↦ by
      obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
      have h := ihomObj₀Equiv_opSquareIso (t.app _ a)
      exact h ▸ (IsStable.isLoopSq_opSquare_iff _).2 (ht a)
  let l : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C := opFunctor.preimage (l' ≫ (opSquareIso C).inv)
  have hl : opFunctor.map l ≫ (opSquareIso C).hom = l' := by
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨l, opFunctor.map_injective ?_, opFunctor.map_injective ?_, fun z ↦ ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage, reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
  · rw [← h₂, ← hl, Functor.map_comp]
    exact (congrArg (_ ≫ ·) hev.symm).trans (Category.assoc _ _ _).symm
  · have h := h₃ (opObjEquiv.symm z)
    rw [← hl] at h
    rw [← IsStable.isLoopSq_opSquare_iff, ← ihomObj₀Equiv_opSquareIso]
    exact h

namespace loopSquares

variable (C) in
/-- **Looping is a trivial fibration in a stable quasicategory**: taking a loop square to its
vertex `(0, 0)` is a trivial fibration. -/
theorem rlp_loop : (monomorphisms SSet.{u}).rlp (loop C) := by
  intro A Z i (_ : Mono i)
  refine ⟨fun {t e} sq ↦ ?_⟩
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := IsStable.exists_extension_of_isLoopSq i (t ≫ (loopSquares C).ι) e
    (by rw [← sq.w, loop_def, Category.assoc]) fun a ↦ (mem_iff _).1 (t.app _ a).property
  refine ⟨⟨⟨lift l hl₃, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (loopSquares C).ι, Category.assoc, lift_ι, hl₁]
  · rw [loop_def, lift_ι_assoc]
    exact hl₂

variable (C) in
/-- **Looping is an equivalence of a stable quasicategory.** -/
theorem isCatEquiv_loop : IsCatEquiv (loop C) :=
  .of_rlp (rlp_loop C)

end loopSquares

end SSet
