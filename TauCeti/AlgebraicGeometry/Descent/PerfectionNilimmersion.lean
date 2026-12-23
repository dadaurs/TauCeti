/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.PerfectionFppf
public import TauCeti.AlgebraicGeometry.Frobenius.PerfectUniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Effective descent on the perfection along nilimmersions and universal homeomorphisms

Let `p` be a prime, let `C_p` be the category of quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme`) and let `F` be a pseudofunctor on schemes. As in
`TauCeti.AlgebraicGeometry.Descent.PerfectionFppf`, the pseudofunctor
`(QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F` on `C_p` is `U ↦ F(U^perf)`.

The perfection does not see nilpotents. More generally it carries every universal homeomorphism
`f : X ⟶ S` of schemes over `𝔽_p` to an isomorphism
(`AlgebraicGeometry.Scheme.Hom.isIso_perfection_of_isUniversalHomeomorphism`). Descent data for
`U ↦ F(U^perf)` relative to `f` are descent data for `F` relative to the isomorphism `f^perf`
(`CategoryTheory.Pseudofunctor.isStackFor_toPseudofunctor_comp_iff`), and every pseudofunctor has
effective descent relative to a presieve that contains an isomorphism, because such a presieve
generates the maximal sieve. Hence `U ↦ F(U^perf)` has effective descent relative to every
presieve of `C_p` that contains a universal homeomorphism. Nothing is assumed about `F`: it need
not be a stack, or a prestack, for any topology.

The main case is a *nilimmersion*, a surjective closed immersion `T₀ ⟶ T`
(`TauCeti.AlgebraicGeometry.IsThickening`), such as the inclusion of the reduction of `T`. For
`F` the pseudofunctor of finite locally free modules, this is how nilpotents are discarded in the
proof that `U ↦ Vect(U^perf)` is a stack for the v-topology (Bhatt–Scholze 2017, Theorem 4.1).
The absolute Frobenius of an object of `C_p` is another universal homeomorphism.

## Main results

* `CategoryTheory.Pseudofunctor.isStackFor_of_contains_isSplitEpi`: every pseudofunctor has
  effective descent relative to a presieve that contains a split epimorphism.
* `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_of_isUniversalHomeomorphism`: for
  every pseudofunctor `F` on schemes, `U ↦ F(U^perf)` has effective descent relative to every
  presieve of `C_p` that contains a universal homeomorphism. The case of the presieve of a single
  universal homeomorphism is stated separately.

The Checks at the end of the file specialize the result to a surjective closed immersion and the
pseudofunctor of finite locally free modules.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.8 and Theorem 4.1.
-/

public section

universe v' u' v u

open CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- Every pseudofunctor has effective descent relative to a presieve that contains a split
epimorphism, for instance an isomorphism: such a presieve generates the maximal sieve. -/
theorem isStackFor_of_contains_isSplitEpi {S Y : C} {R : Presieve S} (f : Y ⟶ S) [IsSplitEpi f]
    (hf : R f) : F.IsStackFor R :=
  (F.isStackFor_iff_of_sieve_eq
    ((Sieve.generate_of_contains_isSplitEpi f hf).trans Sieve.generate_top.symm)).2
    (F.isStackFor_top S)

end CategoryTheory.Pseudofunctor

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime] {S X : QCQSCharPScheme.{u} p}
  (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v', u'})

/-- The perfection functor of `C_p` carries universal homeomorphisms to isomorphisms. -/
instance (f : X ⟶ S) [IsUniversalHomeomorphism f.hom] : IsIso ((perfection p).map f) :=
  inferInstanceAs (IsIso (f.hom.perfection p X.natCast_eq_zero S.natCast_eq_zero))

/-- **Effective descent along universal homeomorphisms.** Let `F` be a pseudofunctor on schemes.
The pseudofunctor `U ↦ F(U^perf)` on `C_p` has effective descent relative to every presieve that
contains a universal homeomorphism, because the perfection of a universal homeomorphism is an
isomorphism. No descent condition is imposed on `F`. -/
theorem isStackFor_perfection_comp_of_isUniversalHomeomorphism (f : X ⟶ S)
    [IsUniversalHomeomorphism f.hom] {R : Presieve S} (hR : R f) :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor R :=
  (Pseudofunctor.isStackFor_toPseudofunctor_comp_iff (perfection p) F R).2
    (F.isStackFor_of_contains_isSplitEpi ((perfection p).map f) (Presieve.map_map hR))

/-- Let `F` be a pseudofunctor on schemes. The pseudofunctor `U ↦ F(U^perf)` on `C_p` has
effective descent relative to a universal homeomorphism, in particular relative to a surjective
closed immersion. -/
theorem isStackFor_perfection_comp_singleton_of_isUniversalHomeomorphism (f : X ⟶ S)
    [IsUniversalHomeomorphism f.hom] :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor (Presieve.singleton f) :=
  isStackFor_perfection_comp_of_isUniversalHomeomorphism F f (Presieve.singleton_self f)

/-! ### Checks -/

/-- Nilimmersions: finite locally free modules on the perfection have effective descent relative
to a surjective closed immersion. -/
example (i : X ⟶ S) [IsClosedImmersion i.hom] [Surjective i.hom] :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (Presieve.singleton i) :=
  have : IsThickening i.hom := {}
  isStackFor_perfection_comp_singleton_of_isUniversalHomeomorphism _ i

end AlgebraicGeometry.QCQSCharPScheme
