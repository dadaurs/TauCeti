/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
public import TauCeti.CategoryTheory.Sites.Descent.Square.CategoricalPullback
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Basic
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Core
import TauCeti.AlgebraicGeometry.Sites.VTopology.BlowupSquare

/-!
# Gluing vector bundles on perfections along abstract blowup squares

Let `p` be a prime, let `C_p` be the category of quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme`) and consider an abstract blowup square
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
in `C_p`: the square is cartesian, `i` is a closed immersion and `f` is proper and an isomorphism
over the complement of `Z`. We prove that a vector bundle on the perfection `Y^perf` is the same as
a vector bundle on `X^perf`, a vector bundle on `Z^perf` and an isomorphism between their pullbacks
to `E^perf`: the pullback functor
`Vect(Y^perf) ⥤ Vect(X^perf) ×_{Vect(E^perf)} Vect(Z^perf)`
to the 2-fibre product, in the form of `CategoryTheory.Limits.CategoricalPullback`, is an
equivalence of categories. The same holds for the groupoids of vector bundles and their
isomorphisms. No Noetherian hypothesis is needed, and `f` need not be locally of finite
presentation.

The proof is formal from descent for the v-topology, and applies to every stack `F` for the
v-topology of `C_p`. The pair `{f, i}` is a v-covering, so objects of `F` over `Y` are descent data
for `{f, i}`; and as `X ×_Y X` is covered by the diagonal and the part over `Z`, descent data for
`{f, i}` are the same as triples. The equivalence is compatible with base change by
`CategoryTheory.Pseudofunctor.toCategoricalPullbackCompPullIso`.

## Main results

* `AlgebraicGeometry.IsAbstractBlowupSquare.isEquivalence_toCategoricalPullback`: for a stack `F`
  for the v-topology, objects over `Y` are equivalent to triples.
* `isEquivalence_toCategoricalPullback_perfection_comp_vectPseudofunctor` and
  `isEquivalence_toCategoricalPullback_core_perfection_comp_vectPseudofunctor`, both in the
  namespace `AlgebraicGeometry.QCQSCharPScheme`: the case of `U ↦ Vect(U^perf)` and of its core.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 4.6 (ii), for Noetherian schemes, and Theorem 4.1 (ii),
  for Witt vectors of length one.
-/

public section

universe v' u' u

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry

open QCQSCharPScheme

variable {p : ℕ} {E X Z Y : QCQSCharPScheme.{u} p} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

namespace IsAbstractBlowupSquare

/-- An abstract blowup square of quasi-compact quasi-separated schemes over `𝔽_p` is cartesian in
the category `C_p` of these schemes. -/
theorem isPullback_qcqsCharPScheme (h : IsAbstractBlowupSquare e.hom q.hom f.hom i.hom) :
    IsPullback e q f i :=
  .of_map (Scheme.isQCQSCharP p).ι (ObjectProperty.hom_ext _ h.isPullback.w) h.isPullback

/-- **Gluing along abstract blowup squares.** Let `F` be a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`. For an abstract blowup square of such schemes,
the functor which sends an object of `F` over `Y` to the triple of its pullbacks to `X` and to `Z`
and of the canonical isomorphism over `E` is an equivalence of categories. -/
theorem isEquivalence_toCategoricalPullback
    (h : IsAbstractBlowupSquare e.hom q.hom f.hom i.hom)
    (F : Pseudofunctor (LocallyDiscrete (QCQSCharPScheme.{u} p)ᵒᵖ) Cat.{v', u'})
    [F.IsStack (vTopology p)] :
    (F.toCategoricalPullback h.isPullback_qcqsCharPScheme.w).IsEquivalence := by
  have := h.isClosedImmersion
  have : Mono i := (Scheme.isQCQSCharP p).ι.mono_of_mono_map (inferInstanceAs (Mono i.hom))
  exact (F.isStackFor_pairArrows_iff_isEquivalence_toCategoricalPullback
    h.isPullback_qcqsCharPScheme (.of_hasPullback f f)
    (h.eqOrFactorsThru_mem_vTopology (.of_hasPullback f f))).1
      (F.isStackFor _ h.ofArrows_pairArrows_mem_vTopology)

end IsAbstractBlowupSquare

namespace QCQSCharPScheme

variable [Fact p.Prime]

/-- **Gluing vector bundles on perfections along an abstract blowup square**
(Bhatt–Scholze 2017, Lemma 4.6 (ii)). For an abstract blowup square of quasi-compact
quasi-separated schemes over `𝔽_p`, pullback is an equivalence from the category of finite locally
free modules on `Y^perf` to the category of triples of a finite locally free module on `X^perf`,
one on `Z^perf` and an isomorphism between their pullbacks to `E^perf`. -/
theorem isEquivalence_toCategoricalPullback_perfection_comp_vectPseudofunctor
    (h : IsAbstractBlowupSquare e.hom q.hom f.hom i.hom) :
    (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toCategoricalPullback
      h.isPullback_qcqsCharPScheme.w).IsEquivalence :=
  h.isEquivalence_toCategoricalPullback _

/-- For an abstract blowup square of quasi-compact quasi-separated schemes over `𝔽_p`, pullback is
an equivalence from the groupoid of finite locally free modules on `Y^perf` and their isomorphisms
to the 2-fibre product of the groupoids of finite locally free modules on `X^perf` and on `Z^perf`
over the groupoid of finite locally free modules on `E^perf`. -/
theorem isEquivalence_toCategoricalPullback_core_perfection_comp_vectPseudofunctor
    (h : IsAbstractBlowupSquare e.hom q.hom f.hom i.hom) :
    (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).core.toCategoricalPullback
      h.isPullback_qcqsCharPScheme.w).IsEquivalence :=
  have := isStack_core_perfection_comp_vectPseudofunctor_vTopology (p := p)
  h.isEquivalence_toCategoricalPullback _

end QCQSCharPScheme

end AlgebraicGeometry
