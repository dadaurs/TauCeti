/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Rank
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfect
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor

/-!
# Vector bundles of fixed rank form a stack for the v-topology

Let `p` be a prime. Finite locally free modules on perfect quasi-compact quasi-separated schemes
over `𝔽_p` form a stack for the v-topology
(`AlgebraicGeometry.PerfectQCQSScheme.isStack_ι_comp_vectPseudofunctor`). This file deduces that the
finite locally free modules of rank `r` also form a stack, and so do the groupoids of these modules
and their isomorphisms. The same holds for the modules of rank `r` on the perfections of all
quasi-compact quasi-separated schemes over `𝔽_p`.

## Main results

* `AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_vectorBundlePseudofunctor_vTopology`:
  the modules of rank `r` on perfections form a stack for the v-topology.
* `AlgebraicGeometry.PerfectQCQSScheme.isStack_ι_comp_vectorBundlePseudofunctor` and
  `AlgebraicGeometry.PerfectQCQSScheme.isStack_ι_comp_core_vectorBundlePseudofunctor`: the modules
  of rank `r` on perfect schemes, and their groupoids, form stacks for the v-topology.
* `AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_vectorBundlePseudofunctor` and
  `AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_core_vectorBundlePseudofunctor`:
  effective descent of these modules relative to a finite v-surjective family of perfect schemes.

Whether a finite locally free module has rank `r` can be checked on a v-surjective family, by
`FiniteLocallyFreeSheaf.forall_rank_eq_iff_forall_pullback_of_jointlySurjective`.

The version for perfections and a finite v-surjective family is the general theorem
`AlgebraicGeometry.QCQSCharPScheme.isEquivalence_toDescentData_perfection_map`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for finite locally free modules, and for Witt vectors of length one.
-/

public section

universe w u

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry

/-! ### The stacks -/

section

variable {p : ℕ} [Fact p.Prime] (r : ℕ)

/-- **Vector bundles of rank `r` on the perfection form a stack for the v-topology.** The
pseudofunctor on `C_p` which sends `U` to the finite locally free modules of rank `r` on the
perfection `U^perf` is a stack for the v-topology. -/
instance QCQSCharPScheme.isStack_perfection_comp_vectorBundlePseudofunctor_vTopology :
    ((perfection.{u} p).op.toPseudofunctor.comp (vectorBundlePseudofunctor r)).IsStack
      (vTopology p) :=
  .of_isStackFor fun _ R hR ↦ by
    have h := ((perfection.{u} p).op.toPseudofunctor.comp vectPseudofunctor).isStackFor' R hR
    rw [Pseudofunctor.isStackFor_toPseudofunctor_comp_iff] at h ⊢
    exact isStackFor_vectorBundlePseudofunctor_of_vectPseudofunctor r h

/-- **Vector bundles of rank `r` on perfect schemes form a stack for the v-topology.** The
pseudofunctor which sends a perfect quasi-compact quasi-separated scheme over `𝔽_p` to the finite
locally free modules of rank `r` on it is a stack for the v-topology. -/
theorem PerfectQCQSScheme.isStack_ι_comp_vectorBundlePseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp (vectorBundlePseudofunctor.{u} r)).IsStack
      (vTopology p) :=
  inferInstance

/-- The pseudofunctor in groupoids which sends a perfect quasi-compact quasi-separated scheme over
`𝔽_p` to the finite locally free modules of rank `r` on it and their isomorphisms is a stack for
the v-topology. -/
theorem PerfectQCQSScheme.isStack_ι_comp_core_vectorBundlePseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp
      (vectorBundlePseudofunctor.{u} r).core).IsStack (vTopology p) :=
  inferInstance

end

/-! ### Descent along a finite v-surjective family of perfect schemes -/

namespace IsVSurjective

variable (p : ℕ) [Fact p.Prime] {ι : Type w} [Finite ι] {Y : Scheme.{u}} {X : ι → Scheme.{u}}
  [QuasiSeparatedSpace Y] [Y.IsPerfect p] [∀ i, CompactSpace (X i)] [∀ i, QuasiSeparatedSpace (X i)]
  [∀ i, (X i).IsPerfect p] {f : ∀ i, X i ⟶ Y}

include p in
/-- **Descent of vector bundles of rank `r` on perfect schemes along v-covers.** Let
`f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated schemes
over `𝔽_p`. Pullback is an equivalence from the category of finite locally free modules of rank `r`
on `Y` to the category of descent data of such modules relative to the family `f`. -/
theorem isEquivalence_toDescentData_vectorBundlePseudofunctor (hf : IsVSurjective f) (r : ℕ) :
    ((vectorBundlePseudofunctor r).toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

include p in
/-- Let `f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p`. Pullback is an equivalence from the groupoid of finite locally free modules of
rank `r` on `Y` and their isomorphisms to the groupoid of descent data relative to the family
`f`. -/
theorem isEquivalence_toDescentData_core_vectorBundlePseudofunctor (hf : IsVSurjective f) (r : ℕ) :
    ((vectorBundlePseudofunctor r).core.toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

end IsVSurjective

end AlgebraicGeometry
