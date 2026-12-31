/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.NerveDiagram
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Natural transformations which preserve last vertices

Let `X` be a simplicial set. The last vertex map from the nerve of the category of simplices of `X`
to `X` sends a map of simplices which preserves the last vertices to a degenerate edge. We show the
corresponding statement for natural transformations: if the components of a transformation
`ν : P ⟶ Q` of diagrams of simplices of `X` preserve last vertices, then the composites of `P` and
`Q` with the last vertex map are equal, and `ν` gives the constant homotopy between them.

## Main results

* `CategoryTheory.ComposableArrows.lastVertices_comp`
* `SSet.SimplexIndex.nerveHomotopy_h_comp_lastVertex`
* `SSet.SimplexIndex.nerveMap_comp_lastVertex_eq`

## References

* J. Lurie, *Higher Topos Theory*, §4.2.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace CategoryTheory.ComposableArrows

/-- Transformations of strings which preserve last vertices are compatible with the maps given by
last vertices. -/
lemma lastVertices_comp {n : ℕ} {d d' : ComposableArrows SimplexCategory n} (α : d ⟶ d')
    (hα : ∀ i, TauCeti.SimplexCategory.preservesTop (α.app i)) :
    d.lastVertices ≫ α.app (Fin.last n) = d'.lastVertices := by
  ext i : 3
  have h := congr(($(α.naturality (homOfLE (Fin.le_last i)))).toOrderHom (Fin.last _))
  refine (congrArg (α.app _).toOrderHom (d.lastVertices_toOrderHom_apply i)).trans (h.trans ?_)
  exact (congrArg ((d'.map (homOfLE (Fin.le_last i))).toOrderHom)
    ((TauCeti.SimplexCategory.preservesTop_iff _).1 (hα i))).trans
      (d'.lastVertices_toOrderHom_apply i).symm

end CategoryTheory.ComposableArrows

namespace SSet.SimplexIndex

variable {X : SSet.{u}} {J : Type u} [SmallCategory J]

private lemma map_map_apply (X : SSet.{u}) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) : X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [op_comp, X.map_comp]
  rfl

/-- Strings of simplices which are related by maps which preserve last vertices define the same
simplex. -/
lemma lastVertex_app_eq {n : ℕ} {P Q : ComposableArrows (SimplexIndex X) n} (α : P ⟶ Q)
    (hα : ∀ i, TauCeti.SimplexCategory.preservesTop (α.app i).down.unop.hom.unop) :
    (lastVertex X).app (op ⦋n⦌) P = (lastVertex X).app (op ⦋n⦌) Q := by
  let D := ULiftHom.down ⋙ CategoryTheory.Functor.Elements.πOp X
  have hP := lastVertex_app_eq_map (𝟭 (SimplexIndex X))
    (ofSimplex (X := nerve (SimplexIndex X)) (n := op ⦋n⦌) P)
  have hQ := lastVertex_app_eq_map (𝟭 (SimplexIndex X))
    (ofSimplex (X := nerve (SimplexIndex X)) (n := op ⦋n⦌) Q)
  refine hP.trans (Eq.trans ?_ hQ.symm)
  have h := ComposableArrows.lastVertices_comp ((D.mapComposableArrows n).map α) hα
  refine Eq.trans ?_ (congrArg (fun g ↦ X.map (Quiver.Hom.op g) (Q.obj (Fin.last n)).val) h)
  have h' : X.map (α.app (Fin.last n)).down.unop.hom (Q.obj (Fin.last n)).val =
    (P.obj (Fin.last n)).val := (α.app (Fin.last n)).down.unop.map_val
  refine (congrArg (X.map _) h'.symm).trans ?_
  exact map_map_apply X _ (α.app (Fin.last n)).down.unop.hom.unop _

variable {P Q : J ⥤ SimplexIndex X} (ν : P ⟶ Q)
  (hν : ∀ j, TauCeti.SimplexCategory.preservesTop (ν.app j).down.unop.hom.unop)

include hν

/-- **A transformation which preserves last vertices gives a constant homotopy.** -/
theorem nerveHomotopy_h_comp_lastVertex :
    ν.nerveHomotopy.h ≫ lastVertex X = fst _ _ ≫ nerveMap Q ≫ lastVertex X := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.nerveHomotopy_h_app]
  let α : (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ ν) ⟶ x.1 ⋙ Q :=
    { app i := ((ComposableArrows.mk₁ ν).map (homOfLE (Fin.le_last _))).app (x.1.obj i)
      naturality i j f := by
        have h := ((ComposableArrows.mk₁ ν).map (homOfLE (Fin.le_last (x.2 j)))).naturality
          (x.1.map f)
        have h' : (ComposableArrows.mk₁ ν).map (homOfLE ((stdSimplex.asOrderHom x.2).monotone
          (leOfHom f))) ≫ (ComposableArrows.mk₁ ν).map (homOfLE (Fin.le_last _)) =
            (ComposableArrows.mk₁ ν).map (homOfLE (Fin.le_last _)) :=
          ((ComposableArrows.mk₁ ν).map_comp _ _).symm
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
        exact congrArg (fun z ↦ NatTrans.app z (x.1.obj i)) h' }
  refine lastVertex_app_eq α fun i ↦ ?_
  have key (a : Fin 2) : TauCeti.SimplexCategory.preservesTop
      (((ComposableArrows.mk₁ ν).map (homOfLE (Fin.le_last a))).app
        (x.1.obj i)).down.unop.hom.unop :=
    match a with
    | 0 => hν _
    | 1 => (TauCeti.SimplexCategory.preservesTop_iff _).2 rfl
  exact key _

/-- Transformations which preserve last vertices do not change the composite with the last vertex
map. -/
theorem nerveMap_comp_lastVertex_eq :
    nerveMap P ≫ lastVertex X = nerveMap Q ≫ lastVertex X := by
  have h := congrArg (ι₀ ≫ ·) (nerveHomotopy_h_comp_lastVertex ν hν)
  exact (congrArg (· ≫ lastVertex X) ν.nerveHomotopy.h₀).symm.trans h

end SSet.SimplexIndex

end
