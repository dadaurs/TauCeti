/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import TauCeti.AlgebraicTopology.SimplicialNerve.Telescope
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.SimplicialThickening

/-!
# Telescopes of simplicial functors

Simplicial functors from the simplicial thickening of a linear order to simplicial sets are homotopy
coherent diagrams, and so have telescopes. We describe the action of the paths in the case of a
strict diagram.

## Main definitions

* `SSet.sHomEval`: the evaluation of a simplex of a function complex.
* `SSet.CoherentAction.ofFunctor`: the homotopy coherent diagram of a simplicial functor.
* `SSet.CoherentAction.ofFunctorMap`: the functoriality of its telescope in the linear order.

## References

* J. Lurie, *Higher Topos Theory*, §§1.1.5 and A.3.
-/

public section

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory SimplicialCategory

universe w

namespace SSet

/-- The evaluation of a simplex of a function complex at a simplex. -/
@[expose]
def sHomEval {X Y : SSet.{w}} {n : SimplexCategoryᵒᵖ} (f : (sHom X Y).obj n) (x : X.obj n) :
    Y.obj n :=
  (show Functor.HomObj X Y _ from f).app n (𝟙 _) x

lemma map_sHomEval {X Y : SSet.{w}} {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (f : (sHom X Y).obj n)
    (x : X.obj n) : Y.map g (sHomEval f x) = sHomEval ((sHom X Y).map g f) (X.map g x) := by
  refine (ConcreteCategory.congr_hom
    ((show Functor.HomObj X Y _ from f).naturality g (𝟙 _)) x).symm.trans ?_
  exact congrArg (fun a ↦ (show Functor.HomObj X Y _ from f).app m a (X.map g x))
    ((Category.id_comp g).trans (Category.comp_id g).symm)

lemma sHomEval_eId {X : SSet.{w}} {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    sHomEval ((eId SSet X).app n PUnit.unit) x = x := (rfl)

lemma sHomEval_eComp {X Y Z : SSet.{w}} {n : SimplexCategoryᵒᵖ} (f : (sHom X Y).obj n)
    (g : (sHom Y Z).obj n) (x : X.obj n) :
    sHomEval ((eComp SSet X Y Z).app n (f, g)) x = sHomEval g (sHomEval f x) := (rfl)

/-- The vertices of a function complex act by the corresponding maps. -/
lemma sHomEval_eHomEquiv {X Y : SSet.{w}} (g : X ⟶ Y) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    sHomEval ((eHomEquiv SSet g).app n PUnit.unit) x = g.app n x := (rfl)

section underlying

variable {C : Type*} [Category.{w} C] [SimplicialCategory C] (U : EnrichedFunctor SSet C SSet.{w})

/-- The ordinary functor underlying a simplicial functor to simplicial sets. -/
@[expose]
def underlyingFunctor : C ⥤ SSet.{w} :=
  ForgetEnrichment.equivInverse SSet C ⋙ U.forget ⋙ ForgetEnrichment.equivFunctor SSet SSet

lemma underlyingFunctor_obj (X : C) : (underlyingFunctor U).obj X = U.obj X := rfl

lemma eHomEquiv_underlyingFunctor_map {X Y : C} (f : X ⟶ Y) :
    eHomEquiv SSet ((underlyingFunctor U).map f) = eHomEquiv SSet f ≫ U.map X Y :=
  Equiv.apply_symm_apply _ _

/-- The underlying map of a morphism is the evaluation at the corresponding vertex. -/
lemma underlyingFunctor_map_app {X Y : C} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (x : (U.obj X).obj n) : ((underlyingFunctor U).map f).app n x =
      sHomEval ((U.map X Y).app n ((eHomEquiv SSet f).app n PUnit.unit)) x := by
  refine (sHomEval_eHomEquiv _ _).symm.trans (congrArg (fun a ↦ sHomEval a x) ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (eHomEquiv_underlyingFunctor_map U f) n)
    PUnit.unit

end underlying

variable {J J' : Type w} [LinearOrder J] [LinearOrder J']

/-- A chain of paths, as a simplex of a mapping simplicial set of the simplicial thickening. -/
@[expose]
def PathChain.toNerve {i j : J} {n : SimplexCategory} (p : PathChain i j n) :
    ((SimplicialThickening.mk i) ⟶[SSet] (SimplicialThickening.mk j)).obj (op n) :=
  show ComposableArrows (SimplicialThickening.Path i j) n.len from
  { obj a :=
      { I := p.val a
        left := (p.property a).1
        right := (p.property a).2.1
        left_le _ hk := ((p.property a).2.2 hk).1
        le_right _ hk := ((p.property a).2.2 hk).2 }
    map h := InducedCategory.homMk (homOfLE (p.val.monotone (leOfHom h))) }

/-- Each path is given by a morphism, and so acts through a morphism. -/
lemma exists_eHomEquiv_eq {C : Type*} [Category.{w} C] [SimplicialCategory C]
    (F : EnrichedFunctor SSet (SimplicialThickening J) C) {i j : J} (p : PathChain i j ⦋0⦌) :
    ∃ f : F.obj ⟨i⟩ ⟶ F.obj ⟨j⟩, ∀ n : SimplexCategory, (eHomEquiv SSet f).app (op n) PUnit.unit =
      (F.map ⟨i⟩ ⟨j⟩).app _ (p.restrict (SimplexCategory.const n ⦋0⦌ 0)).toNerve := by
  let g : 𝟙_ SSet.{w} ⟶ (SimplicialThickening.mk i ⟶[SSet] SimplicialThickening.mk j) :=
    { app n := ↾fun _ ↦ (p.restrict (SimplexCategory.const n.unop ⦋0⦌ 0)).toNerve
      naturality _ _ _ := rfl }
  refine ⟨(eHomEquiv SSet).symm (g ≫ F.map _ _), fun n ↦ ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (Equiv.apply_symm_apply (eHomEquiv SSet) (g ≫ F.map _ _)) (op n)) PUnit.unit

namespace CoherentAction

variable (F : EnrichedFunctor SSet (SimplicialThickening J) SSet.{w})

/-- The homotopy coherent diagram of a simplicial functor to simplicial sets. -/
@[expose]
def ofFunctor : CoherentAction J where
  obj i := F.obj ⟨i⟩
  act x p := sHomEval ((F.map _ _).app _ p.toNerve) x
  map_act f x p := (map_sHomEval _ _ _).trans (congrArg (fun a ↦ sHomEval a _)
    (NatTrans.naturality_apply (F.map _ _) f.op p.toNerve).symm)
  act_refl {i n} x := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id ⟨i⟩) (op n)) PUnit.unit
    exact congrArg (fun a ↦ sHomEval a x) h
  act_trans {i j k n} x p q := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp ⟨i⟩ ⟨j⟩ ⟨k⟩) (op n))
      (by exact (p.toNerve, q.toNerve))
    exact congrArg (fun a ↦ sHomEval a x) h

/-- Precomposition with a monotone map restricts the homotopy coherent diagram. -/
lemma ofFunctor_comp (θ : J' →o J) :
    ofFunctor ((SimplicialThickening.functor θ).comp SSet F) = (ofFunctor F).comap θ := rfl

end CoherentAction

end SSet
