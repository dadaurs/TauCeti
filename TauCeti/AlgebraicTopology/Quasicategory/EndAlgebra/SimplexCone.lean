/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorDescent
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model

/-!
# Simplices of coslices as cones

Let `c` be a vertex of a simplicial set `K`. The `n`-simplices of the coslice `K_{c/}` are the
`(n + 1)`-simplices of `K` with initial vertex `c`. This gives a functor from the category of
simplices of `K_{c/}` to the category of simplices of `K`, with a natural transformation from the
constant functor at `c`.

## Main definitions

* `SSet.SimplexIndex.cone c`: the functor `σ ↦ c ⋆ σ`.
* `SSet.SimplexIndex.coneVertex c`: the transformation from the constant functor.

## Main results

* `SSet.SimplexIndex.nerveMap_cone_comp_lastVertex`: the last vertex maps are compatible with the
  projection of the coslice.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and Proposition 4.2.3.14.
-/

public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace SSet.SimplexIndex

variable {K : SSet.{u}} (c : K _⦋0⦌)

/-- The simplex of `K` which is the cone with vertex `c` over a simplex of the coslice. -/
@[expose, simps]
def cone : SimplexIndex (cosliceModel K c : SSet.{u}) ⥤ SimplexIndex K where
  obj x := ULiftHom.up.obj (op (K.elementsMk (op (vertexJoin.obj x.objDown.unop.obj.unop))
    x.objDown.unop.val.val))
  map f := ULift.up (Quiver.Hom.op ⟨(vertexJoin.map f.down.unop.hom.unop).op,
    congrArg Subtype.val f.down.unop.map_val⟩)
  map_id _ := ULift.ext (Quiver.Hom.unop_inj (Functor.Elements.Hom.ext
    (Quiver.Hom.unop_inj (vertexJoin.map_id _))))
  map_comp _ _ := ULift.ext (Quiver.Hom.unop_inj (Functor.Elements.Hom.ext
    (Quiver.Hom.unop_inj (vertexJoin.map_comp _ _))))

lemma preservesTop_cone_map {x y : SimplexIndex (cosliceModel K c : SSet.{u})} (f : x ⟶ y)
    (hf : TauCeti.SimplexCategory.preservesTop f.down.unop.hom.unop) :
    TauCeti.SimplexCategory.preservesTop ((cone c).map f).down.unop.hom.unop :=
  (TauCeti.SimplexCategory.preservesTop_iff _).2
    ((vertexJoin_map_succ f.down.unop.hom.unop (Fin.last _)).trans
      (congrArg Fin.succ ((TauCeti.SimplexCategory.preservesTop_iff _).1 hf)))

/-- The vertex `c` as a simplex. -/
@[expose]
def vertex : SimplexIndex K := ULiftHom.up.obj (op (K.elementsMk (op ⦋0⦌) c))

/-- The last vertex map on the simplex given by a vertex. -/
lemma lastVertex_app_vertex : (lastVertex K).app (op ⦋0⦌) (nerveEquiv.symm (vertex c)) = c := by
  refine (congrArg ((TauCeti.SSet.lastVertexMap.app K).app (op ⦋0⦌))
    (nerveMapHetero_app_nerveEquiv_symm.{u, 0, u} ULiftHom.down (vertex c))).trans
      ((TauCeti.SSet.lastVertexMap_app_nerveEquiv_symm _).trans ?_)
  refine (congrArg (fun a ↦ K.map a c)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _) : _ = 𝟙 (op ⦋0⦌))).trans ?_
  exact ConcreteCategory.congr_hom (K.map_id _) _

/-- The inclusions of the cone point. -/
@[expose]
def coneVertex : (Functor.const (SimplexIndex (cosliceModel K c : SSet.{u}))).obj (vertex c) ⟶
    cone c where
  app x := ULift.up (Quiver.Hom.op ⟨(SimplexCategory.const ⦋0⦌ (vertexJoin.obj
    x.objDown.unop.obj.unop) 0).op,
      (mem_cosliceModel_obj_iff _ _).1 x.objDown.unop.val.property⟩)
  naturality _ _ f := ULift.ext (Quiver.Hom.unop_inj (Functor.Elements.Hom.ext
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _
      (vertexJoin_map_zero f.down.unop.hom.unop).symm))))

/-- The last vertex of the cone over `σ` is the last vertex of `σ`. -/
lemma nerveMap_cone_comp_lastVertex :
    nerveMap (cone c) ≫ lastVertex K = lastVertex _ ≫ cosliceModelπ K c := by
  ext ⟨⟨n⟩⟩ s
  let s' : ComposableArrows (cosliceModel K c : SSet.{u}).Elementsᵒᵖ n :=
    (ULiftHom.down.mapComposableArrows n).obj s
  have h : ComposableArrows.lastVertices (((Functor.Elements.πOp K).mapComposableArrows n).obj
      ((ULiftHom.down.mapComposableArrows n).obj (((cone c).mapComposableArrows n).obj s))) =
        SimplexCategory.δ 0 ≫ vertexJoin.map (ComposableArrows.lastVertices
          (((Functor.Elements.πOp _).mapComposableArrows n).obj s')) := by
    ext i : 3
    refine (ComposableArrows.lastVertices_toOrderHom_apply _ i).trans ?_
    refine Eq.trans ?_ (vertexJoin_map_succ _ i).symm
    refine Eq.trans ?_ (congrArg Fin.succ (ComposableArrows.lastVertices_toOrderHom_apply
      (((Functor.Elements.πOp _).mapComposableArrows n).obj s') i)).symm
    exact vertexJoin_map_succ _ (Fin.last _)
  have h₁ := TauCeti.SSet.lastVertexMap_app_app
    ((ULiftHom.down.mapComposableArrows n).obj (((cone c).mapComposableArrows n).obj s))
  have h₂ := TauCeti.SSet.lastVertexMap_app_app s'
  have h₃ (S : SSet.{u}) (t : ComposableArrows (SimplexIndex S) n) :
      (lastVertex S).app (op ⦋n⦌) t = (TauCeti.SSet.lastVertexMap.app S).app (op ⦋n⦌)
        ((ULiftHom.down.mapComposableArrows n).obj t) :=
    congrArg ((TauCeti.SSet.lastVertexMap.app S).app _)
      (nerveMapHetero_app.{u, 0, u} (n := op ⦋n⦌) ULiftHom.down t)
  refine (h₃ K (((cone c).mapComposableArrows n).obj s)).trans
    (h₁.trans ((congrArg (fun φ : ⦋n⦌ ⟶ _ ↦ K.map φ.op s'.right.unop.val.val) h).trans ?_))
  refine Eq.trans ?_ (congrArg ((cosliceModelπ K c).app _) ((h₃ _ s).trans h₂)).symm
  exact (K.map_comp_apply (vertexJoin.map (ComposableArrows.lastVertices
      (((Functor.Elements.πOp _).mapComposableArrows n).obj s'))).op (SimplexCategory.δ 0).op
        s'.right.unop.val.val).trans (cosliceModelπ_app c
          ((cosliceModel K c : SSet.{u}).map (ComposableArrows.lastVertices
            (((Functor.Elements.πOp _).mapComposableArrows n).obj s')).op s'.right.unop.val)).symm

end SSet.SimplexIndex

end
