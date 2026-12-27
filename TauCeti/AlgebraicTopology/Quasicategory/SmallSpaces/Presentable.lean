/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RaiseCardinal
import TauCeti.AlgebraicTopology.Quasicategory.SmallClosure
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Compact
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Density
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.LocallySmall

/-!
# Presheaves of spaces are presentable

Let `A` be a quasicategory with a small set of simplices. We prove that the quasicategory
`presheaves A` of presheaves of spaces on `A` is `κ`-accessible for every regular cardinal `κ`
(`SSet.presheaves.isCardinalAccessible`), and that it is presentable
(`SSet.presheaves.isPresentable`). Indeed it is locally small and has small colimits, and every
presheaf is a small colimit of representable presheaves, which are completely compact.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.5.1.1.
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace SSet.presheaves

variable (A : SSet.{w + 1})

/-- The quasicategory of presheaves of spaces on a small simplicial set is locally small. -/
instance isLocallySmall [Small.{w} (Σ n : ℕ, A _⦋n⦌)] : IsLocallySmall.{w} (presheaves A) :=
  have : Small.{w} (Σ n : ℕ, A.op _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n : ℕ, A _⦋n⦌))
  smallSpaces.isLocallySmall_ihom A.op

/-- Presheaves of spaces have small colimits. -/
instance hasColimitsOfSize : HasColimitsOfSize.{w, w + 1} (presheaves A) :=
  hasColimitsOfSize_ihom

variable [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

/-- Presheaves of spaces on a small quasicategory form a `κ`-accessible quasicategory, for every
regular cardinal `κ`. -/
theorem isCardinalAccessible {κ : Cardinal.{w}} (hκ : κ.IsRegular) :
    IsCardinalAccessible (presheaves A) κ := by
  have := small_obj_of_small_sigma.{w} A 0
  have := essentiallySmall_homotopyCategory_fullEnhancedSubcategory.{w, w + 1}
    (Set.range ((yonedaEmbedding A).app (op ⦋0⦌)))
  refine isCardinalAccessible_of_isCardinalCompact.{w, w + 1} (presheaves A) hκ
    (· ∈ Set.range ((yonedaEmbedding A).app (op ⦋0⦌))) ?_ fun x ↦ ?_
  · rintro _ ⟨a, rfl⟩
    exact yonedaEmbedding.isCardinalCompact a κ
  · obtain ⟨K, r, c, hK, hc, hx⟩ := yonedaEmbedding.exists_isColimit x
    exact ⟨K, hK, r ≫ yonedaEmbedding A, fun k ↦ ⟨r.app _ k, rfl⟩, c, hc, ⟨eqToIso (by rw [hx])⟩⟩

/-- **Presheaves of spaces on a small quasicategory form a presentable quasicategory.** -/
instance isPresentable : IsPresentable.{w, w + 1} (presheaves A) where
  exists_cardinal := ⟨_, isCardinalAccessible A Cardinal.isRegular_aleph0⟩

end SSet.presheaves
