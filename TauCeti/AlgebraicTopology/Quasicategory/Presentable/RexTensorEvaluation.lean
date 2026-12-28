/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.InternalHom
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Binary
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Currying

/-!
# Evaluation as a natural transformation of functors of two variables

Let `κ` be a regular cardinal and `A` an essentially small quasicategory with `κ`-small colimits.
The evaluation functors `A × rexFunctors κ A Y ⟶ Y` preserve `κ`-small colimits in each variable.
We show that they form a simplicial natural transformation from the sequence
`(A, rexFunctors κ A Y)` to the sequence `Y`, in the category of functors of several variables.

## Main definitions

* `SSet.RexTensor.pairFunctor hA`: the simplicial functor `T ↦ (A, T)`.
* `SSet.RexTensor.pairHom k hk`: the morphism `(A, T) ⟶ E` given by a functor of two variables.
* `SSet.RexTensor.evaluation hκ hA`: the evaluation.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

/-- The value of the vertex of a function complex given by a map. -/
lemma SSet.ihomObj₀Equiv_symm_app {K X : SSet.{u}} (g : K ⟶ X) {c : SimplexCategoryᵒᵖ}
    (a : op ⦋0⦌ ⟶ c) (v : K.obj c) :
    (show Functor.HomObj _ _ _ from (ihomObj₀Equiv K X).symm g).app c a v = g.app c v := by
  obtain ⟨x, rfl⟩ := (ihomObj₀Equiv K X).surjective g
  rw [Equiv.symm_apply_apply, ihomObj₀Equiv_apply]
  exact congrArg (fun p : op ⦋0⦌ ⟶ c ↦ (show Functor.HomObj _ _ _ from x).app c p v)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The constant simplicial functor. -/
@[expose, simps]
noncomputable def CategoryTheory.EnrichedFunctor.constant {D : Type*} [EnrichedCategory SSet.{v} D]
    {C : Type*} [EnrichedCategory SSet.{v} C] (c : C) : EnrichedFunctor SSet.{v} D C where
  obj _ := c
  map _ _ := toUnit _ ≫ eId SSet c
  map_id d := by
    rw [← Category.assoc, Subsingleton.elim (eId SSet d ≫ toUnit _) (𝟙 _), Category.id_comp]
  map_comp d d' d'' := by
    have h := e_id_comp SSet c c
    ext n
    exact (congrArg (fun f ↦ f.app n ((eId SSet c).app n PUnit.unit)) h).symm

namespace SSet

namespace RexTensor

variable {κ : Cardinal.{w}}

/-- The category of sequences. -/
abbrev Operators (κ : Cardinal.{w}) :=
  MultilinearOperators (shape.{w, w + 1} κ) (objects.{w, w + 1} κ)

/-- The simplicial functor `T ↦ (A, T)`. -/
noncomputable abbrev pairFunctor {A : QCat.{w + 1}} (hA : IsRexObject κ A) :
    EnrichedFunctor SSet.{w + 1} (RexSimplicial.{w, w + 1} κ) (Operators κ) :=
  (Power.lift (J := Fin (FinPointed.mk.{w + 1} 2).len)
    (![EnrichedFunctor.constant (rexMk A hA), EnrichedFunctor.id SSet _] : Fin 2 → _)).comp SSet
      (MultilinearOperators.embedding (.mk 2))

variable (κ) in
/-- The simplicial functor `T ↦ (T)`. -/
noncomputable abbrev singleFunctor :
    EnrichedFunctor SSet.{w + 1} (RexSimplicial.{w, w + 1} κ) (Operators κ) :=
  (Power.lift (J := Fin (FinPointed.mk.{w + 1} 1).len) fun _ ↦ EnrichedFunctor.id SSet _).comp SSet
      (MultilinearOperators.embedding (.mk 1))

section

variable {A T E : QCat.{w + 1}} (hA : IsRexObject κ A) (hT : IsRexObject κ T)
  (hE : IsRexObject κ E)

/-- The members of the sequence `(A, T)` over an element of `⟨1⟩`. -/
noncomputable abbrev pairFam (l : Fin 1)
    (i : FinPointed.Hom.Over (FinPointed.fold.{w + 1} (.mk 2)) l) : SSet.{w + 1} :=
  ((pairFunctor hA).obj (rexMk T hT)).fam i.val

lemma fold_toFun_two (l : Fin 1) (i : Fin 2) :
    (FinPointed.fold.{w + 1} (.mk 2)).toFun i.succ = l.succ := by
  rw [FinPointed.fold_toFun, ite_eq_right (Fin.succ_ne_zero i), Subsingleton.elim l 0]
  rfl

/-- The product of the members of the sequence `(A, T)`. -/
@[expose]
noncomputable def pairIso (l : Fin 1) : piObj (pairFam hA hT l) ≅ A.obj ⊗ T.obj where
  hom := CartesianMonoidalCategory.lift
    (piObj.proj (pairFam hA hT l) ⟨(0 : Fin 2), fold_toFun_two l 0⟩)
    (piObj.proj (pairFam hA hT l) ⟨(1 : Fin 2), fold_toFun_two l 1⟩)
  inv := piObj.lift fun i ↦ match i with
    | ⟨(0 : Fin 2), _⟩ => fst _ _
    | ⟨(1 : Fin 2), _⟩ => snd _ _
  hom_inv_id := piObj.hom_ext fun i ↦ match i with
    | ⟨(0 : Fin 2), _⟩ => rfl
    | ⟨(1 : Fin 2), _⟩ => rfl
  inv_hom_id := by ext n x <;> rfl

/-- The sequence `(A, T)` and the product of `A` and `T` have the same functors of two variables. -/
lemma isLocalEquivalence_pairIso (l : Fin 1) : ColimitSketch.IsLocalEquivalence
    (X := .pi fun i ↦ .ofSSet (shape.{w, w + 1} κ) (pairFam hA hT l i))
    (Y := (ColimitSketch.ofSSet _ A.obj).prod (.ofSSet _ T.obj)) (pairIso hA hT l).hom := by
  refine .of_iso (X := .pi fun i ↦ .ofSSet (shape.{w, w + 1} κ) (pairFam hA hT l i))
    (Y := (ColimitSketch.ofSSet _ A.obj).prod (.ofSSet _ T.obj)) (pairIso hA hT l)
    (fun i φ hφ ↦ ?_) fun i φ hφ ↦ ?_
  · obtain ⟨⟨j, hj⟩, h, h'⟩ := hφ
    match j, hj, h, h' with
    | (0 : Fin 2), _, h, h' =>
      exact .inl ⟨h, h' ⟨(1 : Fin 2), fold_toFun_two l 1⟩ fun h ↦
        (by decide : (1 : Fin 2) ≠ 0) (congrArg Subtype.val h)⟩
    | (1 : Fin 2), _, h, h' =>
      exact .inr ⟨h' ⟨(0 : Fin 2), fold_toFun_two l 0⟩ fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val h), h⟩
  · obtain ⟨h, h'⟩ | ⟨h', h⟩ := hφ
    · refine ⟨⟨(0 : Fin 2), fold_toFun_two l 0⟩, h, fun ⟨j, hj⟩ hj' ↦ ?_⟩
      match j, hj, hj' with
      | (0 : Fin 2), _, hj' => exact absurd rfl hj'
      | (1 : Fin 2), _, _ => exact h'
    · refine ⟨⟨(1 : Fin 2), fold_toFun_two l 1⟩, h, fun ⟨j, hj⟩ hj' ↦ ?_⟩
      match j, hj, hj' with
      | (1 : Fin 2), _, hj' => exact absurd rfl hj'
      | (0 : Fin 2), _, _ => exact h'

variable {hA hT hE} {k : A.obj ⊗ T.obj ⟶ E.obj}

variable (hA hT hE) in
/-- The morphism `(A, T) ⟶ E` given by a functor of two variables. -/
@[expose]
noncomputable def pairHom (k : A.obj ⊗ T.obj ⟶ E.obj)
    (hk : ((ColimitSketch.ofSSet (shape.{w, w + 1} κ) A.obj).prod
      (.ofSSet _ T.obj)).IsContinuous k) :
    (pairFunctor hA).obj (rexMk T hT) ⟶ (singleFunctor κ).obj (rexMk E hE) :=
  ⟨FinPointed.fold (.mk 2), fun l ↦ ⟨(ihomObj₀Equiv _ _).symm ((pairIso hA hT l).hom ≫ k),
    (mem_multilinear_obj_zero_iff _).2 (by
      refine (congrArg (ColimitSketch.IsContinuous _)
        ((ihomObj₀Equiv _ _).apply_symm_apply _)).mpr ?_
      have := hE.hasCardinalSmallColimits
      exact (isLocalEquivalence_pairIso hA hT l).isContinuous_comp
        (((isCardinalShapeFamily_shape.{w, w + 1} κ).hasColimitsOfShapes_iff _).2 this) hk)⟩⟩

/-- The morphism given by a tensor product is coCartesian. -/
lemma isCoCartesian_pairHom {hk} (h : ColimitSketch.IsLocalEquivalence
    (X := (ColimitSketch.ofSSet (shape.{w, w + 1} κ) A.obj).prod (.ofSSet _ T.obj))
      (Y := .ofSSet _ E.obj) k) :
    (SimplicialNerve.edgeMk (pairHom hA hT hE k hk)).IsCoCartesian (proj.{w, w + 1} κ) := by
  refine MultilinearOperators.isCoCartesian_edgeMk _ fun l ↦ ?_
  refine (congrArg (fun f ↦ ColimitSketch.IsLocalEquivalence
    (X := .pi fun i ↦ .ofSSet (shape.{w, w + 1} κ) (pairFam hA hT l i))
      (Y := .ofSSet _ E.obj) f) ((ihomObj₀Equiv _ _).apply_symm_apply _)).mpr ?_
  exact (isLocalEquivalence_pairIso hA hT l).comp h

end

section Evaluation

variable (hκ : κ.IsRegular) {A Y : QCat.{w + 1}} (hA : IsRexObject κ A) (hY : IsRexObject κ Y)

variable (κ A Y) in
/-- The evaluation of functors on `A` with values in `Y`. -/
abbrev evalMap : A.obj ⊗ (rexFunctors κ A.obj Y.obj : SSet) ⟶ Y.obj :=
  A.obj ◁ (rexFunctors κ A.obj Y.obj).ι ≫ (ihom.ev A.obj).app Y.obj

include hA hY in
lemma isContinuous_evalMap : ((ColimitSketch.ofSSet (shape.{w, w + 1} κ) A.obj).prod
    (.ofSSet _ (rexFunctors κ A.obj Y.obj : SSet))).IsContinuous (evalMap κ A Y) := by
  have := hA.hasCardinalSmallColimits
  have := hY.hasCardinalSmallColimits
  have h : curry (evalMap κ A Y) = (rexFunctors κ A.obj Y.obj).ι :=
    (congrArg curry (uncurry_eq _).symm).trans (curry_uncurry _)
  refine (rexFunctors.isContinuous_prod_iff_curry (isCardinalShapeFamily_shape.{w, w + 1} κ) _).2 ?_
  rw [h]
  exact ⟨fun t ↦ rexFunctors.preserves t, fun a ↦ inferInstance⟩

open MultilinearOperators in
/-- The values of a composite of simplices. -/
lemma compSimplex_app {X Y Z : Operators κ} {n : SimplexCategoryᵒᵖ}
    (g : (mapping X Y).obj n) (f : (mapping Y Z).obj n) (l) (c) (a : n ⟶ c) (z) :
    ((compSimplex g f).2 l).val.app c a z = (f.2 l).val.app c a fun j ↦
      (g.2 j.val).val.app c a fun i ↦ z (overIncl g.1 f.1 l j i) := rfl

variable {hA} in
open MultilinearOperators in
/-- The values of the morphism given by a functor of two variables, and of its degeneracies. -/
lemma pairHom_app {T E : QCat.{w + 1}} {hT : IsRexObject κ T} {hE : IsRexObject κ E}
    {k : A.obj ⊗ T.obj ⟶ E.obj} {hk} {n : SimplexCategoryᵒᵖ} (l) (c) (a : n ⟶ c) (v) :
    (((mapping ((pairFunctor hA).obj (rexMk T hT)) ((singleFunctor κ).obj (rexMk E hE))).map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op (pairHom hA hT hE k hk)).2 l).val.app c a v =
        k.app c ((pairIso hA hT l).hom.app c v) :=
  ihomObj₀Equiv_symm_app _ _ _

/-- **Evaluation.** The simplicial natural transformation with components
`(A, rexFunctors κ A Y) ⟶ Y`. -/
@[expose]
noncomputable def evaluation :
    SimplicialTransformation ((rexIhom hκ hA).comp SSet (pairFunctor hA)) (singleFunctor κ) where
  app Y := pairHom hA (hA.rexFunctors hκ Y.property) Y.property
    (evalMap κ A (CatInftyΔ.toQCat.obj Y.obj.obj)) (isContinuous_evalMap hA Y.property)
  naturality Y Y' := by
    ext n x
    let u := (((rexIhom hκ hA).comp SSet (pairFunctor hA)).map Y Y').app n x
    let v := ((singleFunctor κ).map Y Y').app n x
    let r (B : RexSimplicial.{w, w + 1} κ) := (MultilinearOperators.mapping _ _).map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (pairHom hA (hA.rexFunctors hκ B.property) B.property
        (evalMap κ A (CatInftyΔ.toQCat.obj B.obj.obj)) (isContinuous_evalMap hA B.property))
    refine MultilinearOperators.mapping_ext
      (f := (MultilinearOperators.compSimplex u (r Y')).2)
      (g := (MultilinearOperators.compSimplex (r Y) v).2) fun l ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    have h := congrArg (fun f ↦ f.app n x) (rexIhom_map_rexι hκ hA Y.property Y'.property)
    let z₀ := z ⟨(0 : Fin 2), fold_toFun_two l 0⟩
    let z₁ := z ⟨(1 : Fin 2), fold_toFun_two l 1⟩
    have h' := congrArg (fun g ↦ ((g.app c a z₁).app c (𝟙 _)) z₀) h
    refine ((compSimplex_app u (r Y') l c a z).trans (pairHom_app l c a _)).trans (.trans ?_
      (h'.trans (.trans ?_ (compSimplex_app (r Y) v l c a z).symm)))
    · rfl
    · let y : ((ihom Y.obj.obj.obj.toSSet).obj Y'.obj.obj.obj.toSSet).obj n := x.val.val
      refine .trans (b := y.app c (a ≫ 𝟙 _) (z₁.val.app c (𝟙 _) z₀)) rfl ?_
      rw [Category.comp_id]
      refine congrArg (y.app c a) ?_
      refine .trans ?_ (pairHom_app (hA := hA) (hT := hA.rexFunctors hκ Y.property)
        (hE := Y.property) (hk := isContinuous_evalMap hA Y.property) l c a _).symm
      rfl

end Evaluation

end RexTensor

end SSet

end
