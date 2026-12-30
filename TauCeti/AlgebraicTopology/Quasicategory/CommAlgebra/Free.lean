/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.SmallLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.CompactValues
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Accessible
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Comma
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.MonoidalFibers
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RaiseMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.WeaklyTerminal

/-!
# Free commutative algebras

Let `C^⊗` be a `κ`-presentably symmetric monoidal quasicategory for an uncountable regular cardinal
`κ`. We show that the functor `CAlg(C) ⟶ C` which sends a commutative algebra to its underlying
object has a left adjoint. Its values are the free commutative algebras.

The quasicategory `CAlg(C)` has small limits, and the functor preserves them. By the initial object
theorem it remains to find, for each object `c` of `C`, a small family of maps from `c` to
commutative algebras through which all others factor. Such a family exists for `μ`-compact `c`, if
`C^⊗` is `μ`-presentably symmetric monoidal. This holds for all `μ ≥ κ`, and each object of `C` is
`μ`-compact for some `μ`.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.exists_adjunction_forget`: the adjunction between free
  commutative algebras and underlying objects.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.1.3.5 and Example 3.1.3.14.
-/

public section

universe w

open CategoryTheory Simplicial Opposite TauCeti

namespace SSet

variable {X : SSet.{w + 1}} {q : X ⟶ nerve FinPointed.{w + 1}} {κ : Cardinal.{w}}

/-- **Free commutative algebras.** The functor from the commutative algebras in a presentably
symmetric monoidal quasicategory to their underlying objects has a left adjoint. -/
theorem IsCardinalPresentablyMonoidal.exists_adjunction_forget [CoCartesianFibration q]
    (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q) (hκ' : Cardinal.aleph0 < κ) :
    ∃ F : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{w + 1}) ⟶
        ⟨algebraFunctors q, inferInstance⟩,
      Nonempty (Bicategory.Adjunction F (ObjectProperty.homMk (algebraFunctors.forget q))) := by
  have := hq.symmetricMonoidal
  have := hq.hasColimitsOfSize
  have := hq.isCardinalAccessible
  have : IsAccessible.{w} (fiber q (FinPointed.mk 1).vertex : SSet) := ⟨κ, this⟩
  have : IsPresentable.{w, w + 1} (fiber q (FinPointed.mk 1).vertex : SSet) := {}
  have : HasLimitsOfSize.{w, w + 1} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    IsPresentable.hasLimitsOfSize _
  have := algebraFunctors.hasLimitsOfSize.{w, w + 1} q
  have := algebraFunctors.preservesLimitsOfSize_forget.{w, w + 1} q
  have : IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    IsAccessible.isLocallySmall _
  have := algebraFunctors.isLocallySmall.{w, w + 1} q
  refine QCat.exists_adjunction_of_forall_isInitialVertex _ fun c ↦ ?_
  obtain ⟨μ, h, hμ, hc⟩ := IsAccessible.exists_isCardinalCompact.{w} _ c κ
  have := comma.hasLimitsOfSize.{w, w + 1} (algebraFunctors.forget q) c
  obtain ⟨T, _, hT⟩ := algebraFunctors.exists_small_weaklyInitial hq.symmetricMonoidal
    ((hq.of_le hκ' h hμ).hasAccessibleFibers (hκ'.trans_le h)) hμ (hκ'.trans_le h) hc
  exact exists_isInitialVertex_of_weaklyInitial.{w, w + 1} (comma (algebraFunctors.forget q) c) T hT

end SSet
