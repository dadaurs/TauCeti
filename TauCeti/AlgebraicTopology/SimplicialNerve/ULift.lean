/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The universe lift of a simplicial category

The universe lift of a simplicial category `C` has the same objects, and its mapping spaces are the
universe lifts of the mapping spaces of `C`. We show that the simplicial nerve commutes with the
universe lift.

## Main definitions

* `CategoryTheory.SimplicialULift C`: the universe lift of `C`.
* `CategoryTheory.SimplicialULift.mapFunctor F`: the universe lift of a simplicial functor.
* `CategoryTheory.SimplicialULift.nerveIso C`: the simplicial nerve of the universe lift of `C` is
  the universe lift of the simplicial nerve of `C`.

## References

* J. Lurie, *Higher Topos Theory*, Section 1.1.5.
-/

public section

open CategoryTheory EnrichedCategory SimplicialCategory Opposite Simplicial MonoidalCategory

universe a b v u

namespace CategoryTheory

/-- The universe lift of a simplicial category `C`: its objects are the lifts of the objects of `C`,
and its mapping spaces are the universe lifts of the mapping spaces of `C`. -/
structure SimplicialULift (C : Type u) : Type max u a where
  /-- The lift of an object. -/
  up ::
  /-- The underlying object. -/
  down : C

namespace SimplicialULift

variable {C : Type u} [Category.{v} C]

@[simps -isSimp]
instance : Category.{max v b} (SimplicialULift.{a} C) where
  Hom x y := ULift.{b} (x.down ⟶ y.down)
  id x := ⟨𝟙 _⟩
  comp f g := ⟨f.down ≫ g.down⟩

variable [SimplicialCategory C]

@[simps -isSimp Hom]
instance : EnrichedCategory SSet.{max v b} (SimplicialULift.{a} C) where
  Hom x y := SSet.uliftFunctor.{b}.obj (x.down ⟶[SSet.{v}] y.down)
  id x := ⟨fun n ↦ ↾fun _ ↦ ⟨(eId SSet.{v} x.down).app n PUnit.unit⟩, fun n m f ↦ by
    ext
    exact ULift.ext (congr($((eId SSet.{v} x.down).naturality f) PUnit.unit))⟩
  comp x y z := ⟨fun n ↦ ↾fun p ↦ ⟨(eComp SSet.{v} x.down y.down z.down).app n
      ⟨p.1.down, p.2.down⟩⟩, fun n m f ↦ by
    ext p
    exact ULift.ext (congr($((eComp SSet.{v} x.down y.down z.down).naturality f)
      ⟨p.1.down, p.2.down⟩))⟩
  id_comp x y := by
    ext n p
    exact ULift.ext (congr(($(e_id_comp SSet.{v} x.down y.down)).app n p.down))
  comp_id x y := by
    ext n p
    exact ULift.ext (congr(($(e_comp_id SSet.{v} x.down y.down)).app n p.down))
  assoc x y z w := by
    ext n p
    exact ULift.ext (congr(($(e_assoc SSet.{v} x.down y.down z.down w.down)).app n
      ⟨p.1.down, p.2.1.down, p.2.2.down⟩))

/-- The global sections of the universe lift of a mapping space. -/
def unitHomULiftEquiv (X : SSet.{v}) :
    (𝟙_ SSet.{v} ⟶ X) ≃ (𝟙_ SSet.{max v b} ⟶ SSet.uliftFunctor.{b}.obj X) where
  toFun f := ⟨fun n ↦ ↾fun _ ↦ ⟨f.app n PUnit.unit⟩, fun n m g ↦ by
    ext
    exact ULift.ext (congr($(f.naturality g) PUnit.unit))⟩
  invFun f := ⟨fun n ↦ ↾fun _ ↦ (f.app n PUnit.unit).down, fun n m g ↦ by
    ext
    exact congrArg ULift.down (congr($(f.naturality g) PUnit.unit))⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : SimplicialCategory (SimplicialULift.{a} C) where
  homEquiv := Equiv.ulift.trans ((eHomEquiv SSet.{v}).trans (unitHomULiftEquiv.{b} _))
  homEquiv_id x := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    exact ULift.ext (congr(($(eHomEquiv_id SSet.{v} x.down)).app n PUnit.unit))
  homEquiv_comp f g := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    exact ULift.ext (congr(($(eHomEquiv_comp SSet.{v} f.down g.down)).app n PUnit.unit))

/-- The universe lift of a simplicial functor. -/
@[expose]
def mapFunctor {D : Type*} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) :
    EnrichedFunctor SSet.{max v b} (SimplicialULift.{a} C) (SimplicialULift.{a} D) where
  obj x := ⟨F.obj x.down⟩
  map x y := SSet.uliftFunctor.{b}.map (F.map x.down y.down)
  map_id x := by
    ext n p
    exact ULift.ext (congr(($(F.map_id x.down)).app n PUnit.unit))
  map_comp x y z := by
    ext n p
    exact ULift.ext (congr(($(F.map_comp x.down y.down z.down)).app n ⟨p.1.down, p.2.down⟩))

section Nerve

universe r s

private lemma functor_path_ext {J : Type*} [LinearOrder J] {i j : SimplicialThickening J}
    {A : Type*} [Category A] {F G : A ⥤ (i ⟶ j)} (h : ∀ x t, t ∈ (F.obj x).I ↔ t ∈ (G.obj x).I) :
    F = G :=
  Functor.ext (fun x ↦ SimplicialThickening.hom_ext _ _ _ _ (h x)) fun _ _ _ ↦ rfl

/-- The simplicial thickening of a linear order does not depend on the universe: the functor between
the posets of paths. -/
@[expose]
def pathFunctor {J : Type*} [LinearOrder J] (i j : SimplicialThickening (ULift.{r} J)) :
    (i ⟶ j) ⥤ ((⟨⟨i.as.down⟩⟩ : SimplicialThickening (ULift.{s} J)) ⟶ ⟨⟨j.as.down⟩⟩) where
  obj I := ⟨{k | ULift.up k.down ∈ I.I}, I.left, I.right, fun k hk ↦ I.left_le _ hk,
    fun k hk ↦ I.le_right _ hk⟩
  map f := ⟨⟨⟨fun _ hk ↦ f.hom.down.down hk⟩⟩⟩

/-- The simplicial functor with values in the universe lift of `C` given by a simplex of the
simplicial nerve of `C`. -/
@[expose]
def liftSimplex {J : Type} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} J)) C) :
    EnrichedFunctor SSet.{max v b} (SimplicialThickening (ULift.{max v b} J))
      (SimplicialULift.{a} C) where
  obj i := ⟨σ.obj ⟨⟨i.as.down⟩⟩⟩
  map i j := ⟨fun k ↦ ↾fun p ↦ ⟨(σ.map ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩).app k
    (Functor.comp p (pathFunctor i j))⟩, fun k l f ↦ by
      ext p
      exact ULift.ext (congr($((σ.map ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩).naturality f)
        (Functor.comp p (pathFunctor i j))))⟩
  map_id i := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    refine ULift.ext (.trans ?_ (congr(($(σ.map_id ⟨⟨i.as.down⟩⟩)).app n PUnit.unit)))
    refine congrArg ((σ.map _ _).app n) (functor_path_ext fun k t ↦ ?_)
    exact (ULift.ext_iff (x := ULift.up t.down)).trans
      (ULift.ext_iff (x := t) (y := ⟨i.as.down⟩)).symm
  map_comp i j k := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    exact ULift.ext (congr(($(σ.map_comp ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩ ⟨⟨k.as.down⟩⟩)).app n
      ⟨Functor.comp p.1 (pathFunctor i j), Functor.comp p.2 (pathFunctor j k)⟩))

/-- The simplex of the simplicial nerve of `C` given by a simplicial functor with values in the
universe lift. -/
@[expose]
def lowerSimplex {J : Type} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{max v b} (SimplicialThickening (ULift.{max v b} J))
      (SimplicialULift.{a} C)) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} J)) C where
  obj i := (σ.obj ⟨⟨i.as.down⟩⟩).down
  map i j := ⟨fun k ↦ ↾fun p ↦ ((σ.map ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩).app k
    (Functor.comp p (pathFunctor i j))).down, fun k l f ↦ by
      ext p
      exact congrArg ULift.down (congr($((σ.map ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩).naturality f)
        (Functor.comp p (pathFunctor i j))))⟩
  map_id i := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    refine .trans ?_ (congrArg ULift.down
      (congr(($(σ.map_id ⟨⟨i.as.down⟩⟩)).app n PUnit.unit)))
    refine congrArg (fun z ↦ ((σ.map _ _).app n z).down)
      (functor_path_ext fun k t ↦ ?_)
    exact (ULift.ext_iff (x := ULift.up t.down)).trans
      (ULift.ext_iff (x := t) (y := ⟨i.as.down⟩)).symm
  map_comp i j k := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    exact congrArg ULift.down
      (congr(($(σ.map_comp ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩ ⟨⟨k.as.down⟩⟩)).app n
        ⟨Functor.comp p.1 (pathFunctor i j), Functor.comp p.2 (pathFunctor j k)⟩))

variable (C) in
/-- The simplicial nerve of the universe lift of a simplicial category is the universe lift of the
simplicial nerve. -/
def nerveIso : SSet.uliftFunctor.{max a b}.obj (SimplicialNerve C) ≅
    SimplicialNerve.{max v b, max u a} (SimplicialULift.{a} C) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun σ := liftSimplex σ.down
      invFun σ := ⟨lowerSimplex σ⟩
      left_inv σ := ULift.ext (EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ by
        ext k p
        rfl)
      right_inv σ := EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ by
        ext k p
        rfl }) fun f ↦ by
    ext σ
    refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun i j ↦ ?_
    ext k p
    refine ULift.ext (congrArg ((σ.down.map _ _).app k) (functor_path_ext fun x t ↦ ?_))
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨⟨s.down⟩, hs, by
        have h' := congrArg ULift.down h
        exact ULift.ext h'⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨⟨s.down⟩, hs, by
        have h' := congrArg ULift.down h
        exact ULift.ext h'⟩⟩

@[simp]
lemma nerveIso_hom_app_vertexEquiv_symm (x : C) :
    (nerveIso.{a, b} C).hom.app _ ⟨(SimplicialNerve.vertexEquiv C).symm x⟩ =
      (SimplicialNerve.vertexEquiv _).symm ⟨x⟩ :=
  (Equiv.eq_symm_apply _).2 ((SimplicialNerve.vertexEquiv_apply _ _).trans
    (congrArg up ((SimplicialNerve.vertexEquiv_apply _ _).symm.trans
      ((SimplicialNerve.vertexEquiv C).apply_symm_apply x))))

end Nerve

end SimplicialULift

end CategoryTheory
