/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Square.CategoricalPullback
import TauCeti.AlgebraicGeometry.Sites.VTopology.BlowupSquare

/-!
# Gluing objects of a v-stack along abstract blowup squares

Let `p` be a natural number, let `C_p` be the category of quasi-compact quasi-separated schemes
in which `p` vanishes (`AlgebraicGeometry.QCQSCharPScheme`) and let `F` be a stack for the
v-topology of `C_p`. Consider an abstract blowup square
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
in `C_p`: the square is cartesian, `i` is a closed immersion and `f` is proper and an isomorphism
over the complement of `Z`. We prove that an object of `F` over `Y` is the same as an object over
`X`, an object over `Z` and an isomorphism between their pullbacks to `E`. No Noetherian hypothesis
is needed, and `f` need not be locally of finite presentation.

The pair `{f, i}` is a v-covering, so objects of `F` over `Y` are descent data for `{f, i}`; and as
`X ×_Y X` is covered by the diagonal and the part over `Z`, descent data for `{f, i}` are the same
as triples. The equivalence is compatible with base change by
`CategoryTheory.Pseudofunctor.toCategoricalPullbackCompPullIso`.

## Main results

* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.isEquivalence_toCategoricalPullback`: for a
  stack `F` for the v-topology, the pullback functor `F(Y) ⥤ F(X) ×_{F(E)} F(Z)` to the 2-fibre
  product, in the form of `CategoryTheory.Limits.CategoricalPullback`, is an equivalence of
  categories.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 4.6 (ii), for vector bundles on perfections of Noetherian schemes.
-/

public section

universe v' u' u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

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

end TauCeti.AlgebraicGeometry
