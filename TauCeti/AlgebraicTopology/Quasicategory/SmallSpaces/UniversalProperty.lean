/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Cocompletion
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Compact
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Density

/-!
# The universal property of presheaves of spaces

Let `A` be a small quasicategory. The quasicategory of presheaves of spaces on `A` is the free
completion of `A` under small colimits: restriction along the Yoneda embedding is a categorical
equivalence `Fun^L(P(A), D) ⟶ Fun(A, D)` for every quasicategory `D` with small colimits.

## Main results

* `SSet.yonedaEmbedding.isCompletelyCompactGenerating`: the representable presheaves are completely
  compact generators.
* `SSet.yonedaEmbedding.isUniversal`: the universal property.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.1.5.6.
-/

public section

universe w

open CategoryTheory Opposite Simplicial

namespace SSet.yonedaEmbedding

open QCat ColimitSketch

variable (A : SSet.{w + 1}) [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

/-- The representable presheaves are completely compact generators of the quasicategory of
presheaves of spaces. -/
theorem isCompletelyCompactGenerating : IsCompletelyCompactGenerating.{w, w + 1} (C := presheaves A)
    (· ∈ Set.range ((yonedaEmbedding A).app (op ⦋0⦌))) where
  isWeakHomotopyEquivalence_map := by
    rintro _ ⟨a, rfl⟩ K _ p c hc
    exact isWeakHomotopyEquivalence_comma_map a hc
  exists_isColimit x := by
    obtain ⟨K, r, c, hK, hc, hx⟩ := exists_isColimit x
    exact ⟨K, hK, r ≫ yonedaEmbedding A, c, fun k ↦ ⟨r.app _ k, rfl⟩, hc, hx⟩

/-- **The universal property of presheaves of spaces.** For every quasicategory `D` with small
colimits, restriction along the Yoneda embedding is a categorical equivalence from the quasicategory
of functors `presheaves A ⟶ D` that preserve small colimits to `Fun(A, D)`. -/
theorem isUniversal {Q : ObjectProperty QCat.{w + 1}}
    (hQ : ∀ D, Q D → HasColimitsOfSize.{w, w + 1} D.obj) :
    IsUniversal (X := .discrete smallShape.{w, w + 1} A) Q (yonedaEmbedding A) :=
  IsCompletelyCompactGenerating.isUniversal.{w, w + 1} (A := ⟨A, inferInstance⟩)
    (C := ⟨presheaves A, inferInstance⟩) (ObjectProperty.homMk (yonedaEmbedding A))
      isWeakHomotopyEquivalence_map (isCompletelyCompactGenerating A) hQ

end SSet.yonedaEmbedding

end
