/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Re-indexing a finite family with few nonzero members

Let `μ` be a finite family in a preorder with least element `⊥`, for example of natural numbers.
The numbers `#{j | i < μ j}` depend only on the members of `μ` greater than `⊥`. So if there are at
most `#κ'` such members, a family indexed by `κ'` has the same numbers
(`TauCeti.exists_card_filter_lt_eq_card_filter_lt`). For natural numbers, `i ↦ #{j | i < μ j}` is
the partition conjugate to `μ`, and the statement says that the parts of `μ` can be indexed by any
finite type with at least as many elements as there are nonzero parts.
-/

public section

open Finset

namespace TauCeti

/-- If at most `#κ'` members of a finite family `μ` are greater than `⊥`, then there is a family `ν`
indexed by `κ'` which, for every `i`, has as many members greater than `i` as `μ`. -/
theorem exists_card_filter_lt_eq_card_filter_lt {κ κ' α : Type*} [Fintype κ] [Fintype κ']
    [Preorder α] [OrderBot α] [DecidableLT α] {μ : κ → α}
    (h : #{j | ⊥ < μ j} ≤ Fintype.card κ') :
    ∃ ν : κ' → α, ∀ i, #{j | i < ν j} = #{j | i < μ j} := by
  classical
  obtain ⟨g⟩ : Nonempty ({j // ⊥ < μ j} ↪ κ') :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using h)
  refine ⟨Function.extend g (μ ·) ⊥, fun i ↦ (card_bij (fun j hj ↦
    g ⟨j, bot_le.trans_lt (mem_filter.mp hj).2⟩) ?_ ?_ ?_).symm⟩
  · intro j hj
    simpa [g.injective.extend_apply] using hj
  · intro j _ j' _ hjj'
    simpa using hjj'
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, g j = k := by
      by_contra hk'
      simp [Function.extend_apply' _ _ _ hk'] at hk
    exact ⟨j, by simpa [g.injective.extend_apply] using hk, rfl⟩

end TauCeti
