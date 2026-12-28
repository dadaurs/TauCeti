/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects

/-!
# The quasicategory of presentable quasicategories is presentable

Let `κ` be an uncountable regular cardinal. The quasicategory `RexCardinal κ` of small
idempotent complete quasicategories with `κ`-small colimits is `κ`-accessible and has small
colimits. By Gabriel–Ulmer duality the same holds for the quasicategory `PrLCardinal κ` of
`κ`-accessible quasicategories with small colimits and functors that preserve small colimits and
`κ`-compact objects.

The `κ`-compact generators are the quasicategories presented, under `κ`-small colimits, by
`κ`-presentable simplicial sets with marked cocones. They detect equivalences, and pushouts and
coproducts in `RexCardinal κ` are colimits of pushouts and coproducts of generators.

This is not the statement that `PrLCardinal κ` is a `κ`-compact object of a quasicategory of
presentable quasicategories.

## Main results

* `SSet.isCardinalAccessible_rexCardinal`, `SSet.isPresentable_rexCardinal`.
* `SSet.isCardinalAccessible_prLCardinal`, `SSet.isPresentable_prLCardinal`,
  `SSet.cardinalPresentableObjects_prLCardinal`.

## References

* P. Scholze, G. Stefanich, *Geometry and higher category theory*, Theorem 2.9.
* J. Lurie, *Higher Topos Theory*, §5.4.7 and §5.5.7.
-/

public section

open CategoryTheory Limits Simplicial SimplicialNerve

universe w u

namespace SSet

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- **Accessibility of `Rex_κ`.** For an uncountable regular cardinal `κ`, the quasicategory of
small idempotent complete quasicategories with `κ`-small colimits is `κ`-accessible. -/
theorem isCardinalAccessible_rexCardinal (hκ : Cardinal.aleph0 < κ) :
    IsCardinalAccessible (RexCardinal.{w, max w u} κ : SSet.{max w u + 1}) κ := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, u} κ
  obtain ⟨T, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, u} hκ hK
  exact (isCardinalAccessible_rexCardinal_and e hκ hK η hR hη hR').1

/-- For an uncountable regular cardinal `κ`, the quasicategory of small idempotent complete
quasicategories with `κ`-small colimits is presentable. -/
theorem isPresentable_rexCardinal (hκ : Cardinal.aleph0 < κ) :
    IsPresentable.{w, max w u + 1} (RexCardinal.{w, max w u} κ : SSet.{max w u + 1}) :=
  { hasColimitsOfSize_rexCardinal.{w, u} hκ with
    exists_cardinal := ⟨κ, isCardinalAccessible_rexCardinal.{w, u} hκ⟩ }

omit [Fact κ.IsRegular] in
/-- For an uncountable regular cardinal `κ`, the quasicategory `RexCardinal κ` is `κ`-presentable. -/
theorem cardinalPresentableObjects_rexCardinal (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    cardinalPresentableObjects.{w, max w u + 1} κ
      ⟨RexCardinal.{w, max w u} κ, inferInstance⟩ :=
  have : Fact κ.IsRegular := ⟨hκ⟩
  ⟨isCardinalAccessible_rexCardinal.{w, u} hκ', hasColimitsOfSize_rexCardinal.{w, u} hκ'⟩

/-- **Accessibility of `Pr^L_κ`.** For an uncountable regular cardinal `κ`, the quasicategory
`PrLCardinal κ` of `κ`-accessible quasicategories with small colimits, and functors that preserve
small colimits and `κ`-compact objects, is itself `κ`-accessible. -/
theorem isCardinalAccessible_prLCardinal (hκ : Cardinal.aleph0 < κ) :
    IsCardinalAccessible (PrLCardinal.{w, w + 1} κ : SSet.{w + 2}) κ :=
  have h := isCategoricalEquivalence_compactObjectsFunctor.{w} (Fact.out : κ.IsRegular)
  (h.isCardinalAccessible_iff κ).2 (isCardinalAccessible_rexCardinal.{w, w + 1} hκ)

/-- **Presentability of `Pr^L_κ`.** For an uncountable regular cardinal `κ`, the quasicategory
`PrLCardinal κ` is `κ`-accessible and has small colimits; in particular it is presentable. -/
theorem isPresentable_prLCardinal (hκ : Cardinal.aleph0 < κ) :
    IsPresentable.{w, w + 2} (PrLCardinal.{w, w + 1} κ : SSet.{w + 2}) :=
  { hasColimitsOfSize_prLCardinal.{w} (Fact.out : κ.IsRegular) hκ with
    exists_cardinal := ⟨κ, isCardinalAccessible_prLCardinal hκ⟩ }

omit [Fact κ.IsRegular] in
/-- For an uncountable regular cardinal `κ`, the quasicategory `PrLCardinal κ` is an object of the
quasicategory `PrLCardinal κ` for the next universe. -/
theorem cardinalPresentableObjects_prLCardinal (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    cardinalPresentableObjects.{w, w + 2} κ ⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩ :=
  have : Fact κ.IsRegular := ⟨hκ⟩
  ⟨isCardinalAccessible_prLCardinal hκ', (isPresentable_prLCardinal hκ').toHasColimitsOfSize⟩

end SSet
