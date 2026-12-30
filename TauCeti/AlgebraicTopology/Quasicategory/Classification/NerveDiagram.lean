/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Restriction

import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Last vertices of strings in a category of simplices

For a category `J` the last vertex map of the nerve of `J` is the nerve of the functor
`lastObject J` from the category of simplices of `N(J)` to `J` which sends a string to its last
object. For a functor `Q` from `J` to the category of simplices of `X`, a string
`j₀ ⟶ ⋯ ⟶ jₙ` of `J` determines a simplex of `X`, and this is the face of the simplex `Q(jₙ)` on
the images of the last vertices of `Q(j₀), …, Q(jₙ)`. This gives a natural transformation whose
components preserve last vertices.

## Main definitions

* `SSet.SimplexIndex.lastObject`
* `SSet.SimplexIndex.lastVerticesTransformation`

## Main results

* `SSet.SimplexIndex.nerveMap_lastObject`
* `SSet.SimplexIndex.preservesTop_lastVerticesTransformation`

## References

* J. Lurie, *Higher Topos Theory*, §4.2.3.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.SimplexIndex

variable (J : Type u) [SmallCategory J] {J' : Type u} [SmallCategory J'] {X : SSet.{u}}

/-- The functor which sends a string of arrows to its last object. -/
@[expose]
def lastObject : SimplexIndex (nerve J) ⥤ J :=
  ULiftHom.down ⋙ nerve.lastObject J

lemma lastObject_obj (x : SimplexIndex (nerve J)) :
    (lastObject J).obj x = x.objDown.unop.val.obj (Fin.last _) := (rfl)

/-- The last vertex map of the nerve of a category sends a string to its last object. -/
lemma nerveMap_lastObject : nerveMap (lastObject J) = lastVertex (nerve J) := by
  rw [lastVertex, nerve.lastVertexMap_app_nerve]
  exact (nerveMapHetero_comp_nerveMapHetero.{u, 0, u} _ _).symm

variable {J}

/-- The last object functor is natural. -/
lemma map_nerveMap_comp_lastObject (F : J ⥤ J') :
    map (nerveMap F) ⋙ lastObject J' = lastObject J ⋙ F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ((F.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map F _))).symm

/-- The simplex of `X` determined by a string of simplices of `X` is a face of the last one. -/
lemma lastVertex_app_eq_map (Q : J ⥤ SimplexIndex X) (x : SimplexIndex (nerve J)) :
    (nerveMap Q ≫ lastVertex X).app x.dim x.val =
      X.map (ComposableArrows.lastVertices (((ULiftHom.down ⋙
        CategoryTheory.Functor.Elements.πOp X).mapComposableArrows x.dim.unop.len).obj
          (x.val ⋙ Q))).op (Q.obj (x.val.obj (Fin.last _))).val := by
  refine Eq.trans ?_ (TauCeti.SSet.lastVertexMap_app_app
    ((ULiftHom.down.mapComposableArrows _).obj (x.val ⋙ Q)))
  exact congrArg ((TauCeti.SSet.lastVertexMap.app X).app _)
      (nerveMapHetero_app.{u, 0, u} (n := x.dim) ULiftHom.down (x.val ⋙ Q))

/-- The simplex of `X` determined by a string of simplices maps to the last simplex, through the
images of the last vertices. -/
@[expose]
def lastVerticesTransformation (Q : J ⥤ SimplexIndex X) :
    map (nerveMap Q ≫ lastVertex X) ⟶ lastObject J ⋙ Q where
  app x := ULift.up (Quiver.Hom.op ⟨(ComposableArrows.lastVertices (((ULiftHom.down ⋙
        CategoryTheory.Functor.Elements.πOp X).mapComposableArrows x.dim.unop.len).obj
          (x.val ⋙ Q))).op, (lastVertex_app_eq_map Q x).symm⟩)
  naturality x y f := by
    refine hom_ext (Quiver.Hom.unop_inj ?_)
    obtain ⟨@⟨p, y⟩⟩ := y
    obtain ⟨@⟨n, x⟩⟩ := x
    obtain ⟨⟨f, hf⟩⟩ := f
    change p ⟶ n at f
    obtain rfl : (nerve J).map f y = x := hf
    have h : (lastObject J).map (ULift.up (Quiver.Hom.op ⟨f, rfl⟩) :
        (ofSimplex ((nerve J).map f y) : SimplexIndex (nerve J)) ⟶ ofSimplex y) =
          y.map (homOfLE (Fin.le_last (f.unop.toOrderHom (Fin.last _)))) := Category.id_comp _
    refine (ComposableArrows.lastVertices_whiskerLeft_comp (((ULiftHom.down ⋙
      CategoryTheory.Functor.Elements.πOp X).mapComposableArrows _).obj (y ⋙ Q)) f.unop).symm.trans
        ?_
    exact congrArg (fun φ ↦ _ ≫ (Hom.op (Q.map φ)).unop) h.symm

/-- The components of the transformation preserve last vertices. -/
lemma preservesTop_lastVerticesTransformation (Q : J ⥤ SimplexIndex X)
    (x : SimplexIndex (nerve J)) :
    TauCeti.SimplexCategory.preservesTop
      ((lastVerticesTransformation Q).app x).down.unop.hom.unop :=
  (TauCeti.SimplexCategory.preservesTop_iff _).2
    (ComposableArrows.lastVertices_toOrderHom_last _)

end SSet.SimplexIndex

end
