/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Gluing
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULiftFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor
import TauCeti.AlgebraicTopology.Quasicategory.Classification.NerveDiagram

/-!
# The last vertex map of a universe lift

The categories of simplices of a simplicial set and of its universe lift are equivalent, and the
last vertex maps agree. We deduce that functors between categories of simplices which are compatible
with the last vertex maps have the same property after universe lifts.

## Main definitions and results

* `SSet.SimplexIndex.fromULift`: the functor from the simplices of the universe lift.
* `SSet.SimplexIndex.lastVertex_app_down`: compatibility with the last vertex maps.
* `SSet.SimplexIndex.liftFunctor`: the universe lift of a functor between categories of simplices.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.SimplexIndex

open HomotopyCategory

attribute [local instance] uliftCategory

variable {A B : SSet.{u}}

/-- The functor from the category of simplices of the universe lift. -/
abbrev fromULift (B : SSet.{u}) : SimplexIndex (uliftFunctor.{u + 1}.obj B) ⥤ SimplexIndex B :=
  ofULift B ⋙ ULift.downFunctor

/-- The last vertex map is compatible with universe lifts. -/
lemma lastVertex_app_down {n : ℕ}
    (s : ComposableArrows (SimplexIndex (uliftFunctor.{u + 1}.obj B)) n) :
    ((lastVertex (uliftFunctor.{u + 1}.obj B)).app (op ⦋n⦌) s).down =
      (lastVertex B).app (op ⦋n⦌) (s ⋙ fromULift B) :=
  (congrArg ULift.down (lastVertex_app_eq_map (𝟭 _) (ofSimplex
    (X := nerve (SimplexIndex (uliftFunctor.{u + 1}.obj B))) (n := op ⦋n⦌) s))).trans
      (lastVertex_app_eq_map (𝟭 _) (ofSimplex
        (X := nerve (SimplexIndex B)) (n := op ⦋n⦌) (s ⋙ fromULift B))).symm

/-- The universe lift of a functor between categories of simplices. -/
@[expose]
def liftFunctor (H : SimplexIndex A ⥤ SimplexIndex B) :
    SimplexIndex (uliftFunctor.{u + 1}.obj A) ⥤ SimplexIndex (uliftFunctor.{u + 1}.obj B) :=
  fromULift A ⋙ H ⋙ ULift.upFunctor ⋙ (ofULiftEquivalence B).inverse

lemma liftFunctor_comp_fromULift (H : SimplexIndex A ⥤ SimplexIndex B) :
    liftFunctor H ⋙ fromULift B = fromULift A ⋙ H := (rfl)

/-- Universe lifts preserve compatibility with the last vertex maps. -/
lemma nerveMap_liftFunctor_comp_lastVertex {H : SimplexIndex A ⥤ SimplexIndex B} {f : A ⟶ B}
    (h : nerveMap H ≫ lastVertex B = lastVertex A ≫ f) :
    nerveMap (liftFunctor H) ≫ lastVertex _ =
      lastVertex _ ≫ uliftFunctor.{u + 1}.map f := by
  ext ⟨⟨n⟩⟩ s
  refine ULift.ext ((lastVertex_app_down (n := n) (s ⋙ liftFunctor H)).trans ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) (s ⋙ fromULift A)).trans ?_
  exact congrArg (f.app _) (lastVertex_app_down (n := n) s).symm

private lemma homMk_comp_eqToHom {x y x' y' : B _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (h : e.edge = e'.edge) (hx : HomotopyCategory.mk x = .mk x')
    (hy : HomotopyCategory.mk y = .mk y') :
    HomotopyCategory.homMk e ≫ eqToHom hy = eqToHom hx ≫ HomotopyCategory.homMk e' := by
  obtain rfl : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

private lemma mk_lastVertex_app_down (t : SimplexIndex (uliftFunctor.{u + 1}.obj B)) :
    HomotopyCategory.mk ((lastVertex _).app (op ⦋0⦌) (nerveEquiv.symm t)).down =
      .mk ((lastVertex B).app (op ⦋0⦌) (nerveEquiv.symm ((fromULift B).obj t))) :=
  congrArg HomotopyCategory.mk (lastVertex_app_down (n := 0) (ComposableArrows.mk₀ t))

/-- The functors to the homotopy categories given by the last vertex maps are compatible with
universe lifts. -/
noncomputable def lastVertexULiftIso (B : SSet.{u}) :
    nerveHoFunctor (lastVertex (uliftFunctor.{u + 1}.obj B)) ⋙ uliftDown B ≅
      fromULift B ⋙ nerveHoFunctor (lastVertex B) :=
  NatIso.ofComponents (fun t ↦ eqToIso (mk_lastVertex_app_down t)) fun {t t'} f ↦ by
      refine (congrArg (· ≫ _) (uliftDown_map_homMk _)).trans (homMk_comp_eqToHom ?_
        (mk_lastVertex_app_down t) (mk_lastVertex_app_down t'))
      refine (Edge.down_edge _).trans ((congrArg ULift.down (Edge.map_edge _ _)).trans ?_)
      refine (lastVertex_app_down (n := 1) (ComposableArrows.mk₁ f)).trans ?_
      exact (congrArg ((lastVertex B).app (op ⦋1⦌))
        ((fromULift B).mapComposableArrows_obj_mk₁ f)).trans
          (Edge.map_edge (nerve.edgeMk ((fromULift B).map f)) (lastVertex B)).symm

end SSet.SimplexIndex

end
