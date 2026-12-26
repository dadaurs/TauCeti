/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.VTopology.CategoricalPullback
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Basic
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Core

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

The proof applies to every stack for the v-topology of `C_p`
(`TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.isEquivalence_toCategoricalPullback`), and vector
bundles on perfections form such a stack. The equivalence is compatible with base change by
`CategoryTheory.Pseudofunctor.toCategoricalPullbackCompPullIso`.

## Main results

* `isEquivalence_toCategoricalPullback_perfection_comp_vectPseudofunctor` and
  `isEquivalence_toCategoricalPullback_core_perfection_comp_vectPseudofunctor`, both in the
  namespace `AlgebraicGeometry.QCQSCharPScheme`: the case of `U ↦ Vect(U^perf)` and of its core.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 4.6 (ii), for Noetherian schemes, and Theorem 4.1 (ii),
  for Witt vectors of length one.
-/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry

open QCQSCharPScheme

variable {p : ℕ} {E X Z Y : QCQSCharPScheme.{u} p} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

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
