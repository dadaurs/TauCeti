/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic

/-!
# The last step of a Demazure chain of lattices

A Demazure chain `c 0 ⊇ c 1 ⊇ ⋯` of type `μ` of lattices consists of `sup μ` elementary
modifications. Its truncation `c 0 ⊇ ⋯ ⊇ c k` is a Demazure chain whose type has the parts
`min (μ j) k`, and if `sup μ ≤ k + 1`, then `c` is given by its truncation and the modification
`c (k + 1)` of `c k` of rank `#{j | k < μ j}`. In this way the space of chains of type `μ` is built
from a point by a sequence of relative Grassmannians.

The description of a chain by its first step and its tail is in
`TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Cons`.

## Main results

* `TauCeti.ProjectiveLattice.IsDemazureChain.truncate`: the truncation of a Demazure chain.
* `TauCeti.ProjectiveLattice.IsDemazureChain.snoc`: a truncated chain, followed by a modification
  of its last lattice, is a Demazure chain.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.4 and Proposition 8.6.
-/

public section

open Finset

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {κ : Type*} [Fintype κ] {π : B} {μ : κ → ℕ} {c : ℕ → ProjectiveLattice B K V} {k : ℕ}

namespace IsDemazureChain

/-- **Truncation.** The first `k` steps `c 0 ⊇ ⋯ ⊇ c k` of a Demazure chain of type `μ`, continued
constantly, are a Demazure chain whose type has the parts `min (μ j) k`. -/
theorem truncate (hc : IsDemazureChain π μ c) (k : ℕ) :
    IsDemazureChain π (fun j ↦ min (μ j) k) fun i ↦ c (min i k) := by
  intro i
  obtain hi | hi := lt_or_ge i k
  · simpa [hi, hi.le, Nat.succ_le_of_lt hi] using hc i
  · simp [hi, hi.not_gt, hi.trans i.le_succ]

/-- **Adding a last step.** Let `sup μ ≤ k + 1`, let `c` be a Demazure chain whose type has the
parts `min (μ j) k`, and `Λ` a modification of `c k` of rank `#{j | k < μ j}`. Then the sequence
`c 0, …, c k, Λ, Λ, …` is a Demazure chain of type `μ`. -/
theorem snoc (hc : IsDemazureChain π (fun j ↦ min (μ j) k) c) (hμ : univ.sup μ ≤ k + 1)
    {Λ : ProjectiveLattice B K V} (hΛ : IsModification π #{j | k < μ j} (c k) Λ) :
    IsDemazureChain π μ fun i ↦ if i ≤ k then c i else Λ := by
  intro i
  obtain hi | rfl | hi := lt_trichotomy i k
  · simpa [hi, hi.le, Nat.succ_le_of_lt hi] using hc i
  · simpa using hΛ
  · have h (j) : ¬ i < μ j := ((le_sup (mem_univ j)).trans (hμ.trans hi)).not_gt
    simp [h, hi.not_ge, (hi.trans i.lt_succ_self).not_ge]

end IsDemazureChain

end TauCeti.ProjectiveLattice
