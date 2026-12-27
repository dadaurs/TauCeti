/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverPostcomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Families of composition triangles from simplices with two final vertices

Let `g : y ⟶ z` be an edge of a simplicial set `X`. Through `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]`, an
`n`-simplex of the space `Hom^R_X(x, g)` of composition triangles is an `(n + 2)`-simplex of `X`
whose last edge is `g` and whose face spanned by the first `n + 1` vertices is constant at `x`. So a
map `A ⟶ Hom^R_X(x, g)` lifting `a : A ⟶ Hom^R_X(x, y)` is given by a natural family of
`(n + 2)`-simplices with last edge `g`, whose face opposite to the last vertex is prescribed by `a`
(`SSet.rightMappingSpace.postcompSpace.Simplices.lift`). The composites are the faces opposite to
the vertex `n + 1`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 and Proposition 1.2.9.3.
-/

public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace SSet.rightMappingSpace.postcompSpace

variable {X A : SSet.{u}} {x y z : X _⦋0⦌} (g : Edge y z)
  (a : A ⟶ (X.rightMappingSpace x y : SSet.{u}))

/-- A natural family of simplices with last edge `g` and prescribed face opposite to the last
vertex. -/
structure Simplices where
  /-- The simplex with two additional final vertices. -/
  simplex (m : SimplexCategory) (t : A.obj (op m)) : X.obj (op (joinVertex.obj (joinVertex.obj m)))
  map_simplex {m n : SimplexCategory} (f : m ⟶ n) (t : A.obj (op n)) :
    X.map (joinVertex.map (joinVertex.map f)).op (simplex n t) = simplex m (A.map f.op t)
  map_inl (m : SimplexCategory) (t : A.obj (op m)) :
    X.map (joinVertexInl (joinVertex.obj m)).op (simplex m t) = (a.app _ t).val
  map_inr (m : SimplexCategory) (t : A.obj (op m)) :
    X.map (joinVertex.map (joinVertexInr m)).op (simplex m t) = g.edge

namespace Simplices

variable {g a} (P : Simplices g a)

private noncomputable def cone (m : SimplexCategory) (t : A.obj (op m)) :
    join (stdSimplex.obj m) Δ[1] ⟶ X :=
  (show _ ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj m)) from
    (join.stdSimplexIso m.len 1).hom) ≫ yonedaEquiv.symm (P.simplex m t)

private lemma comp_symm {k l : SimplexCategory} (f : k ⟶ l) (s : X.obj (op l)) :
    stdSimplex.map f ≫ yonedaEquiv.symm s = yonedaEquiv.symm (X.map f.op s) := by
  rw [yonedaEquiv_symm_naturality_left]

private lemma inr_cone (m : SimplexCategory) (t : A.obj (op m)) :
    join.inr _ _ ≫ P.cone m t = yonedaEquiv.symm g.edge := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ yonedaEquiv.symm (P.simplex m t))
    (join.inr_comp_stdSimplexIso_one_hom m)).trans ?_
  exact (comp_symm _ _).trans (congrArg _ (P.map_inr m t))

private lemma map_δ_one_cone (m : SimplexCategory) (t : A.obj (op m)) :
    join.map (𝟙 _) (stdSimplex.δ 1) ≫ P.cone m t =
      (join.joinVertexIso m).hom ≫ yonedaEquiv.symm (a.app _ t).val := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ yonedaEquiv.symm (P.simplex m t))
    (join.map_δ_one_comp_stdSimplexIso_one_hom m)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg ((join.joinVertexIso m).hom ≫ ·) ?_)
  exact (comp_symm _ _).trans (congrArg _ (P.map_inl m t))

private lemma map_δ_zero_cone (m : SimplexCategory) (t : A.obj (op m)) :
    join.map (𝟙 _) (stdSimplex.δ 0) ≫ P.cone m t =
      (join.joinVertexIso m).hom ≫
        yonedaEquiv.symm (X.map (joinVertex.map (joinVertexInl m)).op (P.simplex m t)) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ yonedaEquiv.symm (P.simplex m t))
    (join.map_δ_zero_comp_stdSimplexIso_one_hom m)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg ((join.joinVertexIso m).hom ≫ ·) (comp_symm _ _))

private lemma map_cone {m n : SimplexCategory} (f : m ⟶ n) (t : A.obj (op n)) :
    join.map (stdSimplex.map f) (𝟙 _) ≫ P.cone n t = P.cone m (A.map f.op t) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ yonedaEquiv.symm (P.simplex n t))
    (join.map_comp_stdSimplexIso_one_hom f)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (comp_symm _ _).trans (congrArg _ (P.map_simplex f t))

private noncomputable def toSlice : A ⟶ slice (yonedaEquiv.symm g.edge) where
  app n := ↾fun t ↦ slice.objEquiv.symm ⟨P.cone n.unop t, P.inr_cone n.unop t⟩
  naturality n m f := ConcreteCategory.hom_ext _ _ fun t ↦
    slice.objEquiv.injective (Subtype.ext (by
      refine (congrArg Subtype.val (slice.objEquiv.apply_symm_apply _)).trans ?_
      refine (P.map_cone f.unop t).symm.trans ?_
      refine Eq.trans ?_ (slice.objEquiv_map_coe f _).symm
      exact congrArg (join.map (stdSimplex.map f.unop) (𝟙 _) ≫ ·)
        (congrArg Subtype.val (slice.objEquiv.apply_symm_apply
          ⟨P.cone n.unop t, P.inr_cone n.unop t⟩)).symm))

private lemma objEquiv_toSlice {m : SimplexCategory} (t : A.obj (op m)) :
    (slice.objEquiv (P.toSlice.app _ t)).val = P.cone m t :=
  congrArg Subtype.val (slice.objEquiv.apply_symm_apply _)

private lemma toSlice_mem {n : SimplexCategoryᵒᵖ} (t : A.obj n) :
    P.toSlice.app _ t ∈ (postcompSpace x g).obj n := by
  obtain ⟨m⟩ := n
  rw [mem_postcompSpace_iff, slice.π_app, objEquiv_toSlice]
  have h : join.inl (stdSimplex.obj m) (Δ[1] : SSet.{u}) =
      join.inl _ _ ≫ join.map (𝟙 _) (stdSimplex.δ 1) := by
    rw [join.inl_map, Category.id_comp]
  rw [h, Category.assoc, map_δ_one_cone, join.inl_comp_joinVertexIso_hom_assoc, comp_symm,
    Equiv.apply_symm_apply]
  exact ((mem_rightMappingSpace_obj_iff _).1 (a.app _ t).property).1

/-- The family of composition triangles with last edge `g` given by a natural family of simplices
with last edge `g`. -/
noncomputable def lift : A ⟶ (postcompSpace x g : SSet.{u}) :=
  Subcomplex.lift P.toSlice (by
    rintro n _ ⟨t, rfl⟩
    exact P.toSlice_mem t)

private lemma lift_app_coe {m : SimplexCategory} (t : A.obj (op m)) :
    (slice.objEquiv (P.lift.app _ t).val).val = P.cone m t :=
  P.objEquiv_toSlice t

/-- The first edges of the composition triangles are the prescribed ones. -/
@[reassoc (attr := simp)]
lemma lift_src : P.lift ≫ src x g = a := by
  refine NatTrans.ext (funext fun ⟨m⟩ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
  refine Subtype.ext ((src_app_coe g (P.lift.app _ t)).trans ?_)
  rw [lift_app_coe, map_δ_one_cone, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- The composites are the faces opposite to the vertex before the last one. -/
lemma lift_tgt_app_coe {m : SimplexCategory} (t : A.obj (op m)) :
    ((P.lift ≫ tgt x g).app _ t).val =
      X.map (joinVertex.map (joinVertexInl m)).op (P.simplex m t) := by
  refine (tgt_app_coe g (P.lift.app _ t)).trans ?_
  rw [lift_app_coe, map_δ_zero_cone, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

end Simplices

end SSet.rightMappingSpace.postcompSpace
