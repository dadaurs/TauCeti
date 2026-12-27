/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridClass.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic

/-!
# The bisimplicial set of grids of a class

Allowing the two dimensions of a grid of the class to vary independently gives the
bisimplicial set `G.biNerve`. The isomorphism `squareNerveIsoDiagonal`
exhibits the nerve of square grids as its ordinary diagonal, in the form needed for
`restrictedDiagonalMap`. Restricting a square grid to the compactification bisimplex
retains precisely its rectangular subgrids above the diagonal.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Introduction and Definition 4.26.
-/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti.GridClass

variable {C : Type u} [Category.{v} C] (G : GridClass C)

/-- The bisimplicial set whose `(p, q)`-bisimplices are grids of a class
`[p] × [q] ⥤ C` in the class. -/
@[expose]
def biNerve : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type (max u v) where
  obj pq := {F : Fin (pq.1.unop.len + 1) × Fin (pq.2.unop.len + 1) ⥤ C //
    G.Mem F}
  map θ := TypeCat.ofHom fun F =>
    ⟨θ.1.unop.toOrderHom.monotone.functor.prod θ.2.unop.toOrderHom.monotone.functor ⋙ F.val,
      G.prod_comp F.property θ.1.unop.toOrderHom.monotone θ.2.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of square grids is the diagonal of the bisimplicial set of grids of a class,
written as maps from the bisimplices `Δ^{n,n}`. -/
def squareNerveIsoDiagonal :
    G.squareNerve ≅ bisimplex.op ⋙ yoneda.obj G.biNerve :=
  (bisimplexOpCompYonedaObjIso G.biNerve).symm

variable {G} {n : SimplexCategoryᵒᵖ} {pq pq' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}

@[simp]
lemma biNerve_map_apply_coe (θ : pq ⟶ pq')
    (F : G.biNerve.obj pq) :
    (G.biNerve.map θ F).val =
      θ.1.unop.toOrderHom.monotone.functor.prod θ.2.unop.toOrderHom.monotone.functor ⋙ F.val :=
  (rfl)

lemma squareNerveIsoDiagonal_hom_app_apply (F : G.squareNerve.obj n) :
    G.squareNerveIsoDiagonal.hom.app n F =
      (bisimplexHomEquiv G.biNerve n.unop).symm F :=
  bisimplexOpCompYonedaObjIso_inv_app_apply G.biNerve (n := n) F

lemma squareNerveIsoDiagonal_inv_app_apply
    (τ : bisimplex.obj n.unop ⟶ G.biNerve) :
    G.squareNerveIsoDiagonal.inv.app n τ =
      τ.app (n, n) (bisimplex.objEquiv.symm (𝟙 n.unop, 𝟙 n.unop)) :=
  (bisimplexOpCompYonedaObjIso_hom_app_apply _ τ).trans (bisimplexHomEquiv_apply _ _ τ)

/-- The map represented by a grid evaluates a pair of monotone maps by reindexing
independently along the two coordinates. -/
lemma squareNerveIsoDiagonal_hom_app_app_coe (F : G.squareNerve.obj n)
    (x : (bisimplex.{max u v}.obj n.unop).obj pq) :
    ((G.squareNerveIsoDiagonal.hom.app n F).app pq x).val =
      (bisimplex.objEquiv x).1.toOrderHom.monotone.functor.prod
        (bisimplex.objEquiv x).2.toOrderHom.monotone.functor ⋙ F.val := by
  rw [squareNerveIsoDiagonal_hom_app_apply]
  exact congrArg Subtype.val (bisimplexHomEquiv_symm_apply_app G.biNerve
    n.unop F pq x)

/-- The restricted diagonal retains the subgrids for which every first coordinate
is at most every second coordinate. -/
lemma squareNerveIsoDiagonal_restrictedDiagonalMap_app_app_coe
    (F : G.squareNerve.obj n)
    (x : (compactificationBisimplex.{max u v}.obj n.unop).obj pq) :
    (((G.squareNerveIsoDiagonal.hom ≫ restrictedDiagonalMap _).app n F).app pq x).val =
      (compactificationBisimplex.objEquiv x).val.1.toOrderHom.monotone.functor.prod
        (compactificationBisimplex.objEquiv x).val.2.toOrderHom.monotone.functor ⋙ F.val := by
  rw [NatTrans.comp_app, types_comp_apply, restrictedDiagonalMap_app_apply,
    NatTrans.comp_app, types_comp_apply, squareNerveIsoDiagonal_hom_app_app_coe,
    bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app]

end TauCeti.GridClass
