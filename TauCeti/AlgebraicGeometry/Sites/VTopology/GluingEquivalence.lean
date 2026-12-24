/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.AlgebraicGeometry.Sites.VTopology.CategoricalPullback
public import TauCeti.CategoryTheory.Sites.Descent.Square.Monoidal
import TauCeti.CategoryTheory.CatCommSq
import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
import TauCeti.CategoryTheory.Monoidal.CatCommSq

/-!
# Gluing tensor products and duals along abstract blowup squares

Let `p` be a natural number, let `C_p` be the category of quasi-compact quasi-separated schemes
in which `p` vanishes (`AlgebraicGeometry.QCQSCharPScheme`) and let `F` be a stack for the
v-topology of `C_p`. For an abstract blowup square
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
in `C_p`, pullback is an equivalence from the objects of `F` over `Y` to the 2-fibre product
`F(X) ×_{F(E)} F(Z)`
(`AlgebraicGeometry.IsAbstractBlowupSquare.isEquivalence_toCategoricalPullback`). This file bundles
this equivalence as `AlgebraicGeometry.IsAbstractBlowupSquare.gluingEquivalence` and shows that it
is an equivalence of braided monoidal categories if `F` is a monoidal pseudofunctor
(`CategoryTheory.Pseudofunctor.IsMonoidal`) with braided pullback functors.

Write `G` for the equivalence `h.gluingEquivalence F`, so that `G.inverse.obj x` is the object over
`Y` which is glued from the triple `x`. Then:

* `G.functor` commutes with pullback along a morphism of squares by
  `CategoryTheory.Pseudofunctor.toCategoricalPullbackCompPullIso`, and this isomorphism is monoidal
  by `CategoryTheory.Pseudofunctor.isMonoidal_toCategoricalPullbackCompPullIso_hom`;
* `G.inverse` commutes with pullback along a morphism of abstract blowup squares by
  `h.gluingEquivalenceInverseCompPullIso`: the pullback of the object glued from `x` is glued from
  the pullback of `x`. This isomorphism is monoidal too, so by
  `CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom` it is compatible with the comparisons for
  duals below;
* the object glued from a tensor product of triples is the tensor product of the glued objects, by
  `Functor.Monoidal.μIso G.inverse x y`, compatibly with units, associativity and braidings;
* the object glued from the dual of a triple `x` is the dual of the object glued from `x`, by
  `G.inverse.mapRightDualIso x`, compatibly with the evaluations by
  `CategoryTheory.Functor.mapRightDualIso_hom_whiskerRight_evaluation`. Conversely the triple of
  the dual of an object is the dual of its triple, with the comparisons of the pullbacks to `X`
  and `Z` as components
  (`CategoryTheory.Pseudofunctor.mapRightDualIso_toCategoricalPullback_hom_fst`,
  `CategoryTheory.Pseudofunctor.mapRightDualIso_toCategoricalPullback_hom_snd`).

## Main results

* `AlgebraicGeometry.IsAbstractBlowupSquare.gluingEquivalence`: the equivalence.
* `AlgebraicGeometry.IsAbstractBlowupSquare.braidedGluingEquivalenceFunctor` and
  `AlgebraicGeometry.IsAbstractBlowupSquare.braidedGluingEquivalenceInverse`: the equivalence and
  its inverse are braided monoidal functors. The two structures correspond to each other under the
  adjunction: Mathlib provides the instance `(h.gluingEquivalence F).IsMonoidal`.
* `AlgebraicGeometry.IsAbstractBlowupSquare.gluingEquivalenceInverseCompPullIso`: gluing commutes
  with pullback along a morphism of abstract blowup squares. The isomorphism is characterized by
  `AlgebraicGeometry.IsAbstractBlowupSquare.map_gluingEquivalenceInverseCompPullIso_hom_app`, and
  it is monoidal by
  `AlgebraicGeometry.IsAbstractBlowupSquare.isMonoidal_gluingEquivalenceInverseCompPullIso_hom`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 4.6 (ii), for vector bundles on perfections of Noetherian schemes.
-/

public section

universe v' u' u

open CategoryTheory Limits CategoricalPullback MonoidalCategory Opposite
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.IsAbstractBlowupSquare

open QCQSCharPScheme

noncomputable section

variable {p : ℕ} {E X Z Y : QCQSCharPScheme.{u} p} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
  (h : IsAbstractBlowupSquare e.hom q.hom f.hom i.hom)
  (F : LocallyDiscrete (QCQSCharPScheme.{u} p)ᵒᵖ ⥤ᵖ Cat.{v', u'}) [F.IsStack (vTopology p)]

/-- **Gluing along an abstract blowup square.** For a stack `F` for the v-topology on quasi-compact
quasi-separated schemes over `𝔽_p`, this is the equivalence from the category of objects of `F` over
`Y` to the category of triples of an object over `X`, an object over `Z` and an isomorphism between
their pullbacks to `E`. Its inverse sends a triple to the object over `Y` glued from it. -/
@[expose, simps! functor]
def gluingEquivalence :
    F.obj (.mk (op Y)) ≌ (F.map e.op.toLoc).toFunctor ⊡ (F.map q.op.toLoc).toFunctor :=
  have := h.isEquivalence_toCategoricalPullback F
  (F.toCategoricalPullback h.isPullback_qcqsCharPScheme.w).asEquivalence

/-! ### Tensor products -/

section Monoidal

variable [∀ T, MonoidalCategory (F.obj T)] [∀ {T T'} (g : T ⟶ T'), (F.map g).toFunctor.Monoidal]
  [F.IsMonoidal]

/-- For a monoidal pseudofunctor `F`, pullback to triples is strong monoidal. -/
instance monoidalGluingEquivalenceFunctor : (h.gluingEquivalence F).functor.Monoidal :=
  F.monoidalToCategoricalPullback h.isPullback_qcqsCharPScheme.w

/-- For a monoidal pseudofunctor `F`, gluing along an abstract blowup square is strong monoidal: the
object glued from a tensor product of triples is the tensor product of the glued objects. -/
instance monoidalGluingEquivalenceInverse : (h.gluingEquivalence F).inverse.Monoidal :=
  (h.gluingEquivalence F).inverseMonoidal

end Monoidal

section Braided

variable [∀ T, MonoidalCategory (F.obj T)] [∀ T, BraidedCategory (F.obj T)]
  [∀ {T T'} (g : T ⟶ T'), (F.map g).toFunctor.Braided] [F.IsMonoidal]

/-- For a monoidal pseudofunctor `F` with braided pullback functors, pullback to triples is
braided. -/
instance braidedGluingEquivalenceFunctor : (h.gluingEquivalence F).functor.Braided :=
  F.braidedToCategoricalPullback h.isPullback_qcqsCharPScheme.w

/-- For a monoidal pseudofunctor `F` with braided pullback functors, gluing along an abstract blowup
square is braided. -/
instance braidedGluingEquivalenceInverse : (h.gluingEquivalence F).inverse.Braided where
  braided := (h.gluingEquivalence F).toAdjunction.rightAdjointLaxBraided.braided

end Braided

/-! ### Pullback along a morphism of squares -/

section BaseChange

variable {E' X' Z' Y' : QCQSCharPScheme.{u} p} {e' : E' ⟶ X'} {q' : E' ⟶ Z'} {f' : X' ⟶ Y'}
  {i' : Z' ⟶ Y'} (h' : IsAbstractBlowupSquare e'.hom q'.hom f'.hom i'.hom)
  {uX : X' ⟶ X} {uZ : Z' ⟶ Z} {uE : E' ⟶ E} {uY : Y' ⟶ Y}
  (hX : e' ≫ uX = uE ≫ e) (hZ : q' ≫ uZ = uE ≫ q) (hf : uX ≫ f = f' ≫ uY) (hi : uZ ≫ i = i' ≫ uY)

/-- **Gluing commutes with pullback.** For a morphism `(uX, uE, uZ, uY)` between two abstract blowup
squares, the pullback along `uY` of the object glued from a triple is the object glued from the
pullback of the triple along `(uX, uE, uZ)`. -/
def gluingEquivalenceInverseCompPullIso :
    (h.gluingEquivalence F).inverse ⋙ (F.map uY.op.toLoc).toFunctor ≅
      F.pullCategoricalPullback hX hZ ⋙ (h'.gluingEquivalence F).inverse :=
  (CatCommSq.hInv (h.gluingEquivalence F) (F.map uY.op.toLoc).toFunctor
    (F.pullCategoricalPullback hX hZ) (h'.gluingEquivalence F)
    ⟨F.toCategoricalPullbackCompPullIso h.isPullback_qcqsCharPScheme.w
      h'.isPullback_qcqsCharPScheme.w hX hZ hf hi⟩).iso

/-- The isomorphism `gluingEquivalenceInverseCompPullIso` is characterized by its triple: after
identifying the triple of a glued object with the triple from which it is glued, it is the
isomorphism `toCategoricalPullbackCompPullIso` by which triples commute with pullback. -/
@[reassoc]
theorem map_gluingEquivalenceInverseCompPullIso_hom_app
    (x : (F.map e.op.toLoc).toFunctor ⊡ (F.map q.op.toLoc).toFunctor) :
    (h'.gluingEquivalence F).functor.map
        ((h.gluingEquivalenceInverseCompPullIso F h' hX hZ hf hi).hom.app x) ≫
      (h'.gluingEquivalence F).counitIso.hom.app ((F.pullCategoricalPullback hX hZ).obj x) =
    (F.toCategoricalPullbackCompPullIso h.isPullback_qcqsCharPScheme.w
        h'.isPullback_qcqsCharPScheme.w hX hZ hf hi).inv.app
          ((h.gluingEquivalence F).inverse.obj x) ≫
      (F.pullCategoricalPullback hX hZ).map ((h.gluingEquivalence F).counitIso.hom.app x) :=
  CatCommSq.map_hInv_iso_hom_app_comp_counitIso_hom_app ..

variable [∀ T, MonoidalCategory (F.obj T)] [∀ {T T'} (g : T ⟶ T'), (F.map g).toFunctor.Monoidal]
  [F.IsMonoidal]

/-- The isomorphism by which gluing commutes with pullback along a morphism of abstract blowup
squares is monoidal. -/
instance isMonoidal_gluingEquivalenceInverseCompPullIso_hom :
    NatTrans.IsMonoidal (h.gluingEquivalenceInverseCompPullIso F h' hX hZ hf hi).hom :=
  CatCommSq.isMonoidal_hInv_iso_hom (hs := F.isMonoidal_toCategoricalPullbackCompPullIso_hom hX hZ
    h.isPullback_qcqsCharPScheme.w h'.isPullback_qcqsCharPScheme.w hf hi) ..

end BaseChange

end

end AlgebraicGeometry.IsAbstractBlowupSquare
