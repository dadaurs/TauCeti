/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Monoidal.Dual
public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

/-!
# Descent of tensor products and duals of vector bundles along v-covers

Let `p` be a prime and let `f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact
quasi-separated schemes over `𝔽_p`. Pullback is an equivalence from the category of finite locally
free modules on `Y` to the category of descent data of such modules relative to the family `f`
(`AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_vectPseudofunctor`). This file shows
that it is an equivalence of symmetric monoidal categories. The same holds for invertible modules
and, more generally, for every monoidal pseudofunctor `F` on schemes such that `U ↦ F(U^perf)` is a
stack for the v-topology.

Write `e` for the equivalence `hf.descentEquivalence p F`, so that `e.inverse.obj D` is the module
on `Y` obtained by descent from the descent datum `D`. Since `e.inverse` is strong monoidal:

* the module that descends the tensor product of two descent data is the tensor product of the
  modules that descend them, by `Functor.Monoidal.μIso e.inverse D₁ D₂`, compatibly with units,
  associativity and symmetry;
* the module that descends the dual of a descent datum `D` is the dual of the module that descends
  `D`, by `e.inverse.mapRightDualIso D`, compatibly with the evaluations by
  `CategoryTheory.Functor.mapRightDualIso_hom_whiskerRight_evaluation`.

Conversely `e.functor` sends the dual of a module `M` on `Y` to the dual of its canonical descent
datum, by `(F.toDescentData f).mapRightDualIso M`. For finite locally free and for invertible
modules, the components of this isomorphism are the canonical comparisons
`(f i)^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om((f i)^* M, 𝒪_(X i))`, see
`TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Monoidal.Dual`.

## Main results

* `AlgebraicGeometry.IsVSurjective.descentEquivalence`: the descent equivalence.
* `AlgebraicGeometry.IsVSurjective.braidedDescentEquivalenceFunctor` and
  `AlgebraicGeometry.IsVSurjective.braidedDescentEquivalenceInverse`: the equivalence and its
  inverse are braided monoidal functors, if the pullback functors of `F` are braided. The two
  structures correspond to each other under the adjunction: Mathlib provides the instance
  `(hf.descentEquivalence p F).IsMonoidal`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for the descent of vector bundles, for Witt vectors of length one.
-/

public section

universe w v' u' u

open CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.IsVSurjective

noncomputable section

variable (p : ℕ) [Fact p.Prime] {ι : Type w} [Finite ι] {Y : Scheme.{u}} {X : ι → Scheme.{u}}
  [QuasiSeparatedSpace Y] [Y.IsPerfect p] [∀ i, CompactSpace (X i)] [∀ i, QuasiSeparatedSpace (X i)]
  [∀ i, (X i).IsPerfect p] {f : ∀ i, X i ⟶ Y} (hf : IsVSurjective f)
  (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
  [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack (QCQSCharPScheme.vTopology p)]

/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`, and let `f i : X i ⟶ Y` be a finite v-surjective
family of perfect quasi-compact quasi-separated schemes. This is the equivalence from the category
of objects of `F` over `Y` to the category of descent data relative to the family `f`. Its inverse
sends a descent datum to the object over `Y` obtained by descent. -/
@[expose, simps! functor]
def descentEquivalence : F.obj (.mk (op Y)) ≌ F.DescentData f :=
  have := hf.isEquivalence_toDescentData_of_isPerfect p F
  (F.toDescentData f).asEquivalence

section Monoidal

variable [∀ T, MonoidalCategory (F.obj T)] [∀ {T T'} (g : T ⟶ T'), (F.map g).toFunctor.Monoidal]
  [F.IsMonoidal]

/-- For a monoidal pseudofunctor `F`, pullback to descent data is strong monoidal. -/
instance monoidalDescentEquivalenceFunctor : (hf.descentEquivalence p F).functor.Monoidal :=
  inferInstanceAs (F.toDescentData f).Monoidal

/-- For a monoidal pseudofunctor `F`, descent along a v-surjective family is strong monoidal: the
object that descends a tensor product of descent data is the tensor product of the objects that
descend them. -/
instance monoidalDescentEquivalenceInverse : (hf.descentEquivalence p F).inverse.Monoidal :=
  (hf.descentEquivalence p F).inverseMonoidal

end Monoidal

section Braided

variable [∀ T, MonoidalCategory (F.obj T)] [∀ T, BraidedCategory (F.obj T)]
  [∀ {T T'} (g : T ⟶ T'), (F.map g).toFunctor.Braided] [F.IsMonoidal]

/-- For a monoidal pseudofunctor `F` with braided pullback functors, pullback to descent data is
braided. -/
instance braidedDescentEquivalenceFunctor : (hf.descentEquivalence p F).functor.Braided :=
  inferInstanceAs (F.toDescentData f).Braided

/-- For a monoidal pseudofunctor `F` with braided pullback functors, descent along a v-surjective
family is braided. -/
instance braidedDescentEquivalenceInverse : (hf.descentEquivalence p F).inverse.Braided where
  braided := (hf.descentEquivalence p F).toAdjunction.rightAdjointLaxBraided.braided

end Braided

end

end AlgebraicGeometry.IsVSurjective
