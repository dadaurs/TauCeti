/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Monoidal.Dual
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal.Comp
public import TauCeti.CategoryTheory.Sites.Descent.Square.Monoidal

/-!
# Gluing tensor products and duals of vector bundles on perfections

Let `p` be a prime, let `C_p` be the category of quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme`) and consider an abstract blowup square
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
in `C_p`. The pullback functor
`Vect(Y^perf) ⥤ Vect(X^perf) ×_{Vect(E^perf)} Vect(Z^perf)`
is an equivalence of categories, by
`isEquivalence_toCategoricalPullback_perfection_comp_vectPseudofunctor` in the namespace
`AlgebraicGeometry.QCQSCharPScheme`. This file concerns its compatibility with tensor products and
duals. Write `V` for the pseudofunctor `(perfection p).op.toPseudofunctor.comp vectPseudofunctor`,
which sends `U` to `Vect(U^perf)`. It is monoidal, with symmetric and right rigid categories as
values and braided pullback functors, because `vectPseudofunctor` is. The general results of
`TauCeti.AlgebraicGeometry.Sites.VTopology.GluingEquivalence` therefore apply to the equivalence
`h.gluingEquivalence V`:

* it is an equivalence of symmetric monoidal categories, so gluing commutes with tensor products;
* gluing commutes with duals, and the triple of `Mᘁ` is the dual of the triple of `M`;
* both the functor to triples and gluing commute with pullback along a morphism of abstract blowup
  squares, by `CategoryTheory.Pseudofunctor.toCategoricalPullbackCompPullIso` and
  `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.gluingEquivalenceInverseCompPullIso`. These
  isomorphisms are monoidal, that is, compatible with the comparisons for tensor products, and hence
  compatible with the comparisons for duals by
  `CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom`.

Here the dual of a triple has the dual modules on `X^perf` and `Z^perf` as components. This file
identifies the comparison of the triple of `Mᘁ` with the dual of the triple of `M`: its components
are the canonical morphisms `f^* 𝓗om(M, 𝒪) ⟶ 𝓗om(f^* M, 𝒪)` and `i^* 𝓗om(M, 𝒪) ⟶ 𝓗om(i^* M, 𝒪)`
for the perfections of `f` and `i`. The same holds for invertible modules.

The results on tensor products also apply to the core of `V`, whose values are the groupoids of
finite locally free modules and their isomorphisms, by
`CategoryTheory.Pseudofunctor.isMonoidal_core`. The comparisons for duals are isomorphisms, so they
are morphisms of these groupoids.

## Main results

In the namespace `AlgebraicGeometry.QCQSCharPScheme`, the comparison of the triple of a dual with
the dual of the triple:

* `mapRightDualIso_toCategoricalPullback_perfection_comp_vectPseudofunctor_hom_fst` and
  `mapRightDualIso_toCategoricalPullback_perfection_comp_vectPseudofunctor_hom_snd` for finite
  locally free modules;
* `mapRightDualIso_toCategoricalPullback_perfection_comp_invertiblePseudofunctor_hom_fst` and
  `mapRightDualIso_toCategoricalPullback_perfection_comp_invertiblePseudofunctor_hom_snd` for
  invertible modules.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 4.6 (ii), for the gluing of vector bundles on perfections of Noetherian schemes.
* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

universe u

open CategoryTheory Limits CategoricalPullback MonoidalCategory Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime] {E X Z Y : QCQSCharPScheme.{u} p} {e : E ⟶ X} {q : E ⟶ Z}
  {f : X ⟶ Y} {i : Z ⟶ Y} (w : e ≫ f = q ≫ i)

/-- For a finite locally free module `M` on `Y^perf`, the component over `X^perf` of the comparison
of the triple of `Mᘁ` with the dual of the triple of `M` is the canonical morphism
`f^* 𝓗om(M, 𝒪) ⟶ 𝓗om(f^* M, 𝒪)` for the perfection of `f`. -/
theorem mapRightDualIso_toCategoricalPullback_perfection_comp_vectPseudofunctor_hom_fst
    (M : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op Y))) :
    (((((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toCategoricalPullback
        w).mapRightDualIso M).hom.fst).hom.hom =
      ((perfection p).map f).pullbackInternalDualComparison
        ((vectPseudofunctorEquiv ((perfection p).obj Y)).functor.obj M).obj :=
  (congrArg (fun φ ↦ φ.hom.hom)
    (Pseudofunctor.mapRightDualIso_toCategoricalPullback_hom_fst _ w M)).trans
      (mapRightDualIso_vectPseudofunctor_map_hom_hom_hom ((perfection p).map f) M)

/-- For a finite locally free module `M` on `Y^perf`, the component over `Z^perf` of the comparison
of the triple of `Mᘁ` with the dual of the triple of `M` is the canonical morphism
`i^* 𝓗om(M, 𝒪) ⟶ 𝓗om(i^* M, 𝒪)` for the perfection of `i`. -/
theorem mapRightDualIso_toCategoricalPullback_perfection_comp_vectPseudofunctor_hom_snd
    (M : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op Y))) :
    (((((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toCategoricalPullback
        w).mapRightDualIso M).hom.snd).hom.hom =
      ((perfection p).map i).pullbackInternalDualComparison
        ((vectPseudofunctorEquiv ((perfection p).obj Y)).functor.obj M).obj :=
  (congrArg (fun φ ↦ φ.hom.hom)
    (Pseudofunctor.mapRightDualIso_toCategoricalPullback_hom_snd _ w M)).trans
      (mapRightDualIso_vectPseudofunctor_map_hom_hom_hom ((perfection p).map i) M)

/-- For an invertible module `M` on `Y^perf`, the component over `X^perf` of the comparison of the
triple of `Mᘁ` with the dual of the triple of `M` is the canonical morphism
`f^* 𝓗om(M, 𝒪) ⟶ 𝓗om(f^* M, 𝒪)` for the perfection of `f`. -/
theorem mapRightDualIso_toCategoricalPullback_perfection_comp_invertiblePseudofunctor_hom_fst
    (M : ((perfection p).op.toPseudofunctor.comp invertiblePseudofunctor).obj (.mk (op Y))) :
    (((((perfection p).op.toPseudofunctor.comp invertiblePseudofunctor).toCategoricalPullback
        w).mapRightDualIso M).hom.fst).hom.hom =
      ((perfection p).map f).pullbackInternalDualComparison
        ((invertiblePseudofunctorEquiv ((perfection p).obj Y)).functor.obj M).obj :=
  (congrArg (fun φ ↦ φ.hom.hom)
    (Pseudofunctor.mapRightDualIso_toCategoricalPullback_hom_fst _ w M)).trans
      (mapRightDualIso_invertiblePseudofunctor_map_hom_hom_hom ((perfection p).map f) M)

/-- For an invertible module `M` on `Y^perf`, the component over `Z^perf` of the comparison of the
triple of `Mᘁ` with the dual of the triple of `M` is the canonical morphism
`i^* 𝓗om(M, 𝒪) ⟶ 𝓗om(i^* M, 𝒪)` for the perfection of `i`. -/
theorem mapRightDualIso_toCategoricalPullback_perfection_comp_invertiblePseudofunctor_hom_snd
    (M : ((perfection p).op.toPseudofunctor.comp invertiblePseudofunctor).obj (.mk (op Y))) :
    (((((perfection p).op.toPseudofunctor.comp invertiblePseudofunctor).toCategoricalPullback
        w).mapRightDualIso M).hom.snd).hom.hom =
      ((perfection p).map i).pullbackInternalDualComparison
        ((invertiblePseudofunctorEquiv ((perfection p).obj Y)).functor.obj M).obj :=
  (congrArg (fun φ ↦ φ.hom.hom)
    (Pseudofunctor.mapRightDualIso_toCategoricalPullback_hom_snd _ w M)).trans
      (mapRightDualIso_invertiblePseudofunctor_map_hom_hom_hom ((perfection p).map i) M)

end AlgebraicGeometry.QCQSCharPScheme
