/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.PullbackTriangle

import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Acyclic objects for unbounded right derived functors

Let `F : C ⥤ D` be a left exact additive functor between abelian categories. For an object `X` of
`C`, the comparison `F(X)[0] ⟶ RF(X[0])` into the unbounded right derived functor is an isomorphism
if and only if the classical right derived functors `RⁿF(X)` vanish for all `n > 0`
(`CategoryTheory.Functor.isIso_rightDerivedFunctorSingleUnit_zero_app_iff`). If `F` is exact, the
comparisons `F(K) ⟶ RF(K)` for all complexes `K` and `F(X)[n] ⟶ RF(X[n])` for all objects `X` are
isomorphisms.

For the bounded below right derived functor, the criterion is
`CategoryTheory.Functor.isRightAcyclic_iff_isIso_rightDerivedFunctorPlusUnit_app_single`.

## References

* [Stacks Project, Lemma 13.16.4 (Tag 015C)](https://stacks.math.columbia.edu/tag/015C)
-/

public section

open CategoryTheory Limits DerivedCategory

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- For an exact functor `F`, the comparison `F(K) ⟶ RF(K)` is an isomorphism on every complex. -/
instance isIso_rightDerivedFunctorUnith_app [PreservesFiniteColimits F]
    (K : HomotopyCategory C (.up ℤ)) : IsIso (F.rightDerivedFunctorUnith.app K) :=
  IsIso.of_isIso_fac_right (F.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app K)

/-- For an exact functor `F`, the comparison `F(X)[n] ⟶ RF(X[n])` is an isomorphism for every object
`X`. -/
instance isIso_rightDerivedFunctorSingleUnit_app [PreservesFiniteColimits F] (n : ℤ) (X : C) :
    IsIso ((F.rightDerivedFunctorSingleUnit n).app X) := by
  rw [rightDerivedFunctorSingleUnit_app]
  infer_instance

/-- For a left exact functor `F` and an object `X`, the comparison `F(X)[0] ⟶ RF(X[0])` is an
isomorphism if and only if the classical right derived functors `RⁿF(X)` vanish for all `n > 0`. -/
theorem isIso_rightDerivedFunctorSingleUnit_zero_app_iff [HasInjectiveResolutions C] (X : C) :
    IsIso ((F.rightDerivedFunctorSingleUnit 0).app X) ↔
      ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj X) := by
  refine ⟨fun h n ↦ ?_, fun h ↦ (isIso_iff _ _).2 fun n ↦ ?_⟩
  · refine IsZero.of_iso ?_ ((F.rightDerivedFunctorHomologyIso (n + 1)).app X).symm
    exact (isZero_homologyFunctor_obj_singleFunctor_obj (F.obj X) (by lia)).of_iso
      ((homologyFunctor D _).mapIso (asIso ((F.rightDerivedFunctorSingleUnit 0).app X))).symm
  · obtain rfl | hn := eq_or_ne n 0
    · infer_instance
    · refine (isZero_homologyFunctor_obj_singleFunctor_obj _ hn).isIso ?_ _
      have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj X
      obtain hn | hn := lt_or_gt_of_ne hn
      · exact isZero_of_isGE (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0 n hn
      · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = (q + 1 : ℕ) := ⟨(n - 1).toNat, by lia⟩
        exact (h q).of_iso ((F.rightDerivedFunctorHomologyIso (q + 1)).app X)

end CategoryTheory.Functor
