/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfect
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor

/-!
# Vector bundles of fixed rank form a stack for the v-topology

Let `f i : X i ⟶ Y` be a v-surjective family of schemes. The `f i` are jointly surjective on points,
so the rank function of a finite locally free module on `Y` is determined by the rank functions of
its pullbacks to the `X i`, and it is constant of value `r` if and only if those are.

Let `p` be a prime. Finite locally free modules on perfect quasi-compact quasi-separated schemes
over `𝔽_p` form a stack for the v-topology
(`AlgebraicGeometry.PerfectQCQSScheme.isStack_ι_comp_vectPseudofunctor`). This file deduces that the
finite locally free modules of rank `r` also form a stack, and so do the groupoids of these modules
and their isomorphisms. The same holds for the modules of rank `r` on the perfections of all
quasi-compact quasi-separated schemes over `𝔽_p`.

## Main results

* `AlgebraicGeometry.IsVSurjective.rank_eq_iff_forall_pullback` and
  `AlgebraicGeometry.IsVSurjective.isConstantRank_iff_forall_pullback`: the rank function of a
  finite locally free module, and whether it is constant of value `r`, can be checked on a
  v-surjective family.
* `AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_fixedRankPseudofunctor_vTopology`: the
  modules of rank `r` on perfections form a stack for the v-topology.
* `AlgebraicGeometry.PerfectQCQSScheme.isStack_ι_comp_fixedRankPseudofunctor` and
  `AlgebraicGeometry.PerfectQCQSScheme.isStack_ι_comp_core_fixedRankPseudofunctor`: the modules of
  rank `r` on perfect schemes, and their groupoids, form stacks for the v-topology.
* `AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_fixedRankPseudofunctor` and
  `AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_core_fixedRankPseudofunctor`:
  effective descent of these modules relative to a finite v-surjective family of perfect schemes.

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

/-! ### The rank along a v-surjective family -/

namespace IsVSurjective

variable {ι : Type w} {Y : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ Y}

/-- A property holds at every point of `Y` if and only if it holds at the images of the points of
the members of a v-surjective family: the members are jointly surjective. -/
private theorem forall_iff (hf : IsVSurjective f) {P : Y → Prop} :
    (∀ y, P y) ↔ ∀ i x, P (f i x) :=
  ⟨fun h i x ↦ h _, fun h y ↦ by
    obtain ⟨i, x, rfl⟩ := hf.exists_mem_range y
    exact h i x⟩

/-- Let `f i : X i ⟶ Y` be a v-surjective family of schemes. Two finite locally free modules on `Y`
have the same rank function if and only if their pullbacks to every `X i` do. -/
theorem rank_eq_iff_forall_pullback (hf : IsVSurjective f) (E F : FiniteLocallyFreeSheaf Y) :
    E.rank = F.rank ↔ ∀ i, ((FiniteLocallyFreeSheaf.pullback (f i)).obj E).rank =
      ((FiniteLocallyFreeSheaf.pullback (f i)).obj F).rank := by
  simp only [LocallyConstant.ext_iff, FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact hf.forall_iff

/-- Let `f i : X i ⟶ Y` be a v-surjective family of schemes. A finite locally free module on `Y` has
constant rank `r` if and only if its pullback to every `X i` has constant rank `r`. -/
theorem isConstantRank_iff_forall_pullback (hf : IsVSurjective f) (E : FiniteLocallyFreeSheaf Y)
    (r : ℕ) :
    FiniteLocallyFreeSheaf.isConstantRank Y r E ↔
      ∀ i, FiniteLocallyFreeSheaf.isConstantRank (X i) r
        ((FiniteLocallyFreeSheaf.pullback (f i)).obj E) := by
  simp only [FiniteLocallyFreeSheaf.isConstantRank_iff, FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact hf.forall_iff

end IsVSurjective

/-! ### The stacks -/

section

variable {p : ℕ} [Fact p.Prime] (r : ℕ)

/-- **Vector bundles of rank `r` on the perfection form a stack for the v-topology.** The
pseudofunctor on `C_p` which sends `U` to the finite locally free modules of rank `r` on the
perfection `U^perf` is a stack for the v-topology. -/
instance QCQSCharPScheme.isStack_perfection_comp_fixedRankPseudofunctor_vTopology :
    ((perfection.{u} p).op.toPseudofunctor.comp (fixedRankPseudofunctor r)).IsStack
      (vTopology p) :=
  .of_isStackFor fun _ R hR ↦ by
    have h := ((perfection.{u} p).op.toPseudofunctor.comp vectPseudofunctor).isStackFor' R hR
    rw [Pseudofunctor.isStackFor_toPseudofunctor_comp_iff] at h ⊢
    exact isStackFor_fixedRankPseudofunctor_of_vectPseudofunctor r h

/-- **Vector bundles of rank `r` on perfect schemes form a stack for the v-topology.** The
pseudofunctor which sends a perfect quasi-compact quasi-separated scheme over `𝔽_p` to the finite
locally free modules of rank `r` on it is a stack for the v-topology. -/
theorem PerfectQCQSScheme.isStack_ι_comp_fixedRankPseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp (fixedRankPseudofunctor.{u} r)).IsStack
      (vTopology p) :=
  inferInstance

/-- The pseudofunctor in groupoids which sends a perfect quasi-compact quasi-separated scheme over
`𝔽_p` to the finite locally free modules of rank `r` on it and their isomorphisms is a stack for
the v-topology. -/
theorem PerfectQCQSScheme.isStack_ι_comp_core_fixedRankPseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp
      (fixedRankPseudofunctor.{u} r).core).IsStack (vTopology p) :=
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
theorem isEquivalence_toDescentData_fixedRankPseudofunctor (hf : IsVSurjective f) (r : ℕ) :
    ((fixedRankPseudofunctor r).toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

include p in
/-- Let `f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p`. Pullback is an equivalence from the groupoid of finite locally free modules of
rank `r` on `Y` and their isomorphisms to the groupoid of descent data relative to the family
`f`. -/
theorem isEquivalence_toDescentData_core_fixedRankPseudofunctor (hf : IsVSurjective f) (r : ℕ) :
    ((fixedRankPseudofunctor r).core.toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

end IsVSurjective

end AlgebraicGeometry
