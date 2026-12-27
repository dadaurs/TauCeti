/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SkeletalColimits
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCoproduct
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPushout

/-!
# Small colimits of `κ`-presentable quasicategories

Let `κ` be an uncountable regular cardinal. We show that the quasicategory `PrLCardinal κ` of
`κ`-presentable quasicategories, and functors that preserve small colimits and `κ`-compact objects,
has all small colimits. By Gabriel–Ulmer duality it is equivalent to the quasicategory
`RexCardinal κ`, which has small coproducts and pushouts.

## Main results

* `SSet.hasColimitsOfSize_rexCardinal`: small colimits in `RexCardinal κ`.
* `SSet.hasColimitsOfSize_prLCardinal`: small colimits in `PrLCardinal κ`.

## References

* J. Lurie, *Higher Topos Theory*, Section 5.5.3 and Section 5.5.7.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 2.9.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open QCat

variable {κ : Cardinal.{w}}

/-- For an uncountable cardinal `κ`, the quasicategory of essentially small idempotent complete
quasicategories with `κ`-small colimits has small colimits. -/
theorem hasColimitsOfSize_rexCardinal (hκ : Cardinal.aleph0 < κ) :
    HasColimitsOfSize.{w, max w u + 1} (RexCardinal.{w, max w u} κ) :=
  hasColimitsOfSize_of_pushouts_and_coproducts.{w, max w u + 1}
    (exists_isColimit_rexCardinal_horn₂₀.{w, u} hκ)
    fun _ _ ↦ exists_isColimit_rexCardinal_sigma.{w, u} hκ

/-- **Small colimits of `κ`-presentable quasicategories.** For an uncountable regular cardinal `κ`,
the quasicategory of `κ`-presentable quasicategories has small colimits. -/
theorem hasColimitsOfSize_prLCardinal (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    HasColimitsOfSize.{w, w + 2} (PrLCardinal.{w, w + 1} κ) := by
  have := hasColimitsOfSize_rexCardinal.{w, w + 1} hκ'
  exact ⟨fun K g ↦ ((isCategoricalEquivalence_compactObjectsFunctor hκ).exists_isColimit g
    (HasColimitsOfSize.exists_isColimit.{w, w + 2} _)).imp fun _ h ↦ h.1⟩

end SSet
