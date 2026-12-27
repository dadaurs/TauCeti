/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits

/-!
# Finite products in quasicategories

A quasicategory has finite products if every diagram indexed by a finite set, viewed as a constant
simplicial set, has a limit (`SSet.HasFiniteProducts`). This includes the empty product, that is, a
terminal vertex (`SSet.HasFiniteProducts.exists_isTerminalVertex`).

## References

* J. Lurie, *Higher Topos Theory*, §4.4.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

/-- A simplicial set `C`, typically a quasicategory, *has finite products* if every diagram
`p : J ⟶ C` indexed by a finite set `J` has a limit cone. -/
class HasFiniteProducts (C : SSet.{u}) : Prop where
  exists_isLimit {J : Type u} [Finite J] (p : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ C) :
    ∃ c, slice.IsLimit p c

/-- A simplicial set with all small limits has finite products. -/
instance (C : SSet.{u}) [HasLimitsOfSize.{u, u} C] : HasFiniteProducts C where
  exists_isLimit p := hasLimitsOfSize_iff_forall_exists_isLimit.1 inferInstance p

/-- A simplicial set with finite products has a terminal vertex, the empty product. -/
lemma HasFiniteProducts.exists_isTerminalVertex (C : SSet.{u}) [HasFiniteProducts C] :
    ∃ x, C.IsTerminalVertex x := by
  let K : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}
  have hK : ¬ K.Nonempty :=
    fun ⟨x⟩ ↦ x.elim
  obtain ⟨c, hc⟩ := HasFiniteProducts.exists_isLimit ((isInitialOfNotNonempty hK).to C)
  exact ⟨_, (slice.isLimit_iff_isTerminalVertex_π _ hK c).1 hc⟩

end SSet
