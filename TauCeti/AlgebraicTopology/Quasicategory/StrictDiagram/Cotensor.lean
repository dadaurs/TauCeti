/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearOver
public import TauCeti.AlgebraicTopology.SimplicialCategory.Collage

/-!
# Cotensors of simplicial copresheaves

Let `M` be a simplicial copresheaf on a locally Kan simplicial category `C` and let `K` be a
simplicial set. The simplicial sets `Fun(K, M X)^≃`, the largest Kan complexes in the simplicial
sets of functors if `M X` is a quasicategory, form a simplicial copresheaf, since all edges of the
mapping simplicial sets of `C` are equivalences. For a monomorphism `K ⟶ K'` the restriction maps
are Kan fibrations.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.cotensor M K`: the copresheaf `X ↦ Fun(K, M X)^≃`.
* `CategoryTheory.SimplicialCopresheaf.cotensorMap M k`: the restriction along `k : K ⟶ K'`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.kanComplex_cotensor`.
* `CategoryTheory.SimplicialCopresheaf.fibration_cotensorMap_app`.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3 and §4.2.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : SimplicialCopresheaf C)

/-- The action of the mapping simplicial sets on the simplicial sets of functors. -/
@[expose]
def ihomAct (K : SSet.{v}) (X Y : C) :
    (ihom K).obj (M.obj X) ⊗ (X ⟶[SSet] Y) ⟶ (ihom K).obj (M.obj Y) where
  app n := ↾fun x ↦ show Functor.HomObj _ _ _ from
    { app c a := ↾fun y ↦ (M.act X Y).app c
        ((show Functor.HomObj _ _ _ from x.1).app c a y, (X ⟶[SSet] Y).map a x.2)
      naturality {c d} f a := by
        ext y
        refine .trans ?_ (NatTrans.naturality_apply (M.act X Y) f _)
        exact congrArg₂ (fun b b' ↦ (M.act X Y).app d (b, b'))
          (ConcreteCategory.congr_hom ((show Functor.HomObj _ _ _ from x.1).naturality f a) y)
          ((X ⟶[SSet] Y).map_comp_apply a f x.2) }
  naturality n m f := by
    ext x
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext y
    exact congrArg (fun b ↦ (M.act X Y).app c
      ((show Functor.HomObj _ _ _ from x.1).app c (f ≫ a) y, b))
        ((X ⟶[SSet] Y).map_comp_apply f a x.2).symm

variable [∀ X Y : C, KanComplex (X ⟶[SSet] Y)]

lemma range_ihomAct_le (K : SSet.{v}) (X Y : C) :
    Subcomplex.range (((ihom K).obj (M.obj X)).core.ι ▷ (X ⟶[SSet] Y) ≫ M.ihomAct K X Y) ≤
      ((ihom K).obj (M.obj Y)).core := by
  refine le_trans ?_ (image_core_le (M.ihomAct K X Y))
  rw [core_tensor, core_eq_top (X := X ⟶[SSet] Y)]
  rintro n _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨(x.val, y), ⟨x.property, trivial⟩, rfl⟩

/-- The simplicial copresheaf `X ↦ Fun(K, M X)^≃`. -/
@[expose]
def cotensor (K : SSet.{v}) : SimplicialCopresheaf C where
  obj X := ((ihom K).obj (M.obj X)).core
  act X Y := Subcomplex.lift _ (M.range_ihomAct_le K X Y)
  act_id X := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (Functor.functorHom_ext fun c a ↦ ?_))
    ext y
    let z : (M.obj X).obj c := (show Functor.HomObj _ _ _ from x.val).app c a y
    exact (congrArg (fun b ↦ (M.act X X).app c (z, b)) (NatTrans.naturality_apply (eId SSet X) a
      PUnit.unit).symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_id X) c) z)
  act_comp X Y Z := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (Functor.functorHom_ext fun c a ↦ ?_))
    ext y
    let z : (M.obj X ⊗ (X ⟶[SSet] Y) ⊗ (Y ⟶[SSet] Z) : SSet.{v}).obj c :=
      ((show Functor.HomObj _ _ _ from x.1.val).app c a y,
        ((X ⟶[SSet] Y) ⊗ (Y ⟶[SSet] Z)).map a x.2)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_comp X Y Z) c) z).trans
      (congrArg (fun b ↦ (M.act X Z).app c (z.1, b))
        (NatTrans.naturality_apply (eComp SSet X Y Z) a x.2))

omit [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] in
private lemma core_map_app_val {Y Z : SSet.{v}} (f : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (x : (Y.core : SSet).obj n) : ((core.map f).app n x).val = f.app n x.val := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (core.map_ι f) n) x
  exact h

omit [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] in
private lemma core_map_pre_app {K K' : SSet.{v}} (k : K ⟶ K') (Y : SSet.{v})
    {n c : SimplexCategoryᵒᵖ} (x : (((ihom K').obj Y).core : SSet).obj n) (a : n ⟶ c)
    (y : K.obj c) : Functor.HomObj.app ((core.map ((pre k).app Y)).app n x).val c a y =
      Functor.HomObj.app x.val c a (k.app c y) :=
  (congrArg (fun z : ((ihom K).obj Y).obj n ↦ Functor.HomObj.app z c a y)
    (core_map_app_val ((pre k).app Y) x)).trans (pre_app_app_app k x.val a y)

/-- The restriction of functors along a map of simplicial sets. -/
@[expose]
def cotensorMap {K K' : SSet.{v}} (k : K ⟶ K') : Hom (M.cotensor K') (M.cotensor K) where
  app X := core.map ((pre k).app (M.obj X))
  naturality X Y := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (Functor.functorHom_ext fun c a ↦ ?_))
    ext y
    exact (core_map_pre_app k _ _ a y).trans (congrArg (fun b ↦ (M.act X Y).app c
      (b, (X ⟶[SSet] Y).map a x.2)) (core_map_pre_app k _ x.1 a y).symm)

/-- The value of the restriction of a functor. -/
lemma cotensorMap_app_app {K K' : SSet.{v}} (k : K ⟶ K') (X : C) {n c : SimplexCategoryᵒᵖ}
    (x : ((M.cotensor K').obj X).obj n) (a : n ⟶ c) (y : K.obj c) :
    Functor.HomObj.app (((M.cotensorMap k).app X).app n x).val c a y =
      Functor.HomObj.app x.val c a (k.app c y) :=
  core_map_pre_app k _ x a y

/-- The copresheaves `X ↦ Fun(K, M X)^≃` have values in Kan complexes. -/
theorem kanComplex_cotensor (hM : ∀ X, (M.obj X).Quasicategory) (K : SSet.{v}) (X : C) :
    KanComplex ((M.cotensor K).obj X) :=
  have := hM X
  inferInstanceAs (KanComplex (((ihom K).obj (M.obj X)).core : SSet))

open HomotopicalAlgebra modelCategoryQuillen in
/-- Restriction along a monomorphism is a pointwise Kan fibration. -/
theorem fibration_cotensorMap_app (hM : ∀ X, (M.obj X).Quasicategory) {K K' : SSet.{v}}
    (k : K ⟶ K') [Mono k] (X : C) : Fibration ((M.cotensorMap k).app X) :=
  have := hM X
  inferInstanceAs (Fibration (core.map ((pre k).app (M.obj X))))

end CategoryTheory.SimplicialCopresheaf
