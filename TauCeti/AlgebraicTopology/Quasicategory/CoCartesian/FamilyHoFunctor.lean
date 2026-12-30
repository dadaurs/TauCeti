/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom

/-!
# Families of functors to a homotopy category

Let `E : N(C) × W ⟶ X` be a family of functors from a category `C` to a quasicategory `X`, with
parameters in a simplicial set `W`. Each vertex of `W` gives a functor from `C` to the homotopy
category of `X`, and each edge of `W` gives a natural transformation.

## Main definitions

* `SSet.familyHoFunctor E w`: the functor `C ⥤ X.HomotopyCategory` given by `w`.
* `SSet.familyHoFunctorMap E s`: the natural transformation given by an edge `s`.

## Main results

* `SSet.isHomLift_familyHoFunctor_map`: if `E` lies over a functor `G`, then the images of the
  morphisms `f` lie over `G.map f`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet

open HomotopyCategory

variable {C : Type u} [Category.{u} C] {W X : SSet.{u}} (E : nerve C ⊗ W ⟶ X)

/-- The functor to the homotopy category given by a parameter. -/
@[expose]
noncomputable def familyHoFunctor (w : W _⦋0⦌) : C ⥤ X.HomotopyCategory where
  obj x := .mk (E.app _ (nerveEquiv.symm x, w))
  map f := homMk (((nerve.edgeMk f).tensor (Edge.id w)).map E)
  map_id x := by
    refine Eq.trans ?_ (homMk_id _)
    refine congrArg homMk (Edge.ext ?_)
    refine (congrArg (fun e : (nerve C) _⦋1⦌ ↦ E.app (op ⦋1⦌) (e, W.σ 0 w))
      (nerve.σ_zero_nerveEquiv_symm x).symm).trans ?_
    exact (σ_naturality_apply E 0
      ((nerveEquiv.symm x, w) : (nerve C ⊗ W : SSet.{u}) _⦋0⦌)).trans (Edge.id_edge _).symm
  map_comp f g := (homMk_comp_homMk
    ((((nerve.nonempty_compStruct_iff f g _).2 rfl).some.tensor (.idComp (Edge.id w))).map E)).symm

/-- The natural transformation given by an edge of the parameters. -/
@[expose]
noncomputable def familyHoFunctorMap {w w' : W _⦋0⦌} (s : Edge w w') :
    familyHoFunctor E w ⟶ familyHoFunctor E w' where
  app x := homMk (((Edge.id (nerveEquiv.symm x)).tensor s).map E)
  naturality x y f := by
    change homMk (((nerve.edgeMk f).tensor (Edge.id w)).map E) ≫
        homMk (((Edge.id (nerveEquiv.symm y)).tensor s).map E) =
      homMk (((Edge.id (nerveEquiv.symm x)).tensor s).map E) ≫
        homMk (((nerve.edgeMk f).tensor (Edge.id w')).map E)
    exact (homMk_comp_homMk (((Edge.CompStruct.compId (nerve.edgeMk f)).tensor
      (.idComp s)).map E)).trans
        (homMk_comp_homMk (((Edge.CompStruct.idComp (nerve.edgeMk f)).tensor
          (.compId s)).map E)).symm

lemma isHomLift_familyHoFunctor_map {S : Type u} [Category.{u} S] {q : X ⟶ nerve S} {G : C ⥤ S}
    (h : E ≫ q = fst _ _ ≫ nerveMap G) (w : W _⦋0⦌) {x y : C} (f : x ⟶ y) :
    (toBase q).IsHomLift (G.map f) ((familyHoFunctor E w).map f) := by
  refine isHomLift_homMk_iff.2 ?_
  refine (congrArg (fun g ↦ g.app (op ⦋1⦌) ((nerve.edgeMk f).edge, (Edge.id w).edge)) h).trans ?_
  exact nerveMap_app_mk₁ G f

lemma isHomLift_familyHoFunctorMap_app {S : Type u} [Category.{u} S] {q : X ⟶ nerve S} {G : C ⥤ S}
    (h : E ≫ q = fst _ _ ≫ nerveMap G) {w w' : W _⦋0⦌} (s : Edge w w') (x : C) :
    (toBase q).IsHomLift (𝟙 (G.obj x)) ((familyHoFunctorMap E s).app x) := by
  refine isHomLift_homMk_iff.2 ?_
  refine (congrArg (fun g ↦ g.app (op ⦋1⦌) ((Edge.id (nerveEquiv.symm x)).edge, s.edge)) h).trans ?_
  refine Eq.trans (congrArg ((nerveMap G).app _) ?_) (nerveMap_app_mk₁ G (𝟙 x)) |>.trans ?_
  · exact (Edge.id_edge _).trans (nerve.σ_zero_nerveEquiv_symm x)
  · exact congrArg (fun k ↦ (nerve.edgeMk k).edge) (G.map_id x)

end SSet
