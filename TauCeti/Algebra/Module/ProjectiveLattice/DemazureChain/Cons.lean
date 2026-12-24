/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic

/-!
# The first step of a Demazure chain of lattices

A Demazure chain `c 0 ⊇ c 1 ⊇ ⋯` of type `μ` of lattices consists of an elementary modification
`c 1` of `c 0` of rank `#{j | 0 < μ j}` and a Demazure chain `c 1 ⊇ c 2 ⊇ ⋯` of type `μ - 1`, whose
parts are `μ j - 1`. This file proves this recursive description, together with the statement that
the two chains have the same last lattice. It is the form for chains of lattices of the description
of Demazure filtrations in `Ideal.DemazureFiltration.equivSigma`, and it allows induction on the
largest part of `μ`.

The chain that starts with `Λ` and continues with `c` is written `fun i ↦ i.casesOn Λ c`.

## Main results

* `TauCeti.ProjectiveLattice.isDemazureChain_casesOn_iff`: `Λ ⊇ c 0 ⊇ c 1 ⊇ ⋯` is a Demazure chain
  of type `μ` exactly when `c 0` is a modification of `Λ` of rank `#{j | 0 < μ j}` and `c` is a
  Demazure chain of type `μ - 1`.
* `TauCeti.ProjectiveLattice.IsDemazureChain.tail`: the tail of a chain of type `μ` has type
  `μ - 1`.
* `TauCeti.ProjectiveLattice.IsDemazureChain.apply_sup_sub_one_add_one`: a chain and its tail have
  the same last lattice.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017): the recursion is the identity `Dem_λ(Q) = Dem_{λ-1}(Fil¹ Q)` in the proof of
  Proposition 7.11, here for chains of lattices as in Definition 8.4 and Proposition 8.6.
-/

public section

open Finset

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {κ : Type*} [Fintype κ] {π : B} {μ : κ → ℕ} {c : ℕ → ProjectiveLattice B K V}

namespace IsDemazureChain

/-- The tail of a Demazure chain of type `μ` is a Demazure chain of type `μ - 1`. -/
theorem tail (hc : IsDemazureChain π μ c) : IsDemazureChain π (μ - 1) fun i ↦ c (i + 1) :=
  fun i ↦ by simpa [Nat.lt_sub_iff_add_lt] using hc (i + 1)

/-- A Demazure chain and its tail have the same last lattice. -/
theorem apply_sup_sub_one_add_one (hc : IsDemazureChain π μ c) :
    c (univ.sup (μ - 1) + 1) = c (univ.sup μ) := by
  have h : univ.sup (μ - 1) ≤ univ.sup μ := sup_mono_fun fun j _ ↦ Nat.sub_le _ _
  exact (hc.tail.eq_of_sup_le h).symm.trans (hc.eq_of_sup_le (Nat.le_succ _))

end IsDemazureChain

/-- The sequence `Λ, c 0, c 1, …` is a Demazure chain of type `μ` exactly when `c 0` is a
modification of `Λ` of rank `#{j | 0 < μ j}` and `c` is a Demazure chain of type `μ - 1`. -/
theorem isDemazureChain_casesOn_iff {Λ : ProjectiveLattice B K V} :
    IsDemazureChain π μ (fun i ↦ i.casesOn Λ c) ↔
      IsModification π #{j | 0 < μ j} Λ (c 0) ∧ IsDemazureChain π (μ - 1) c := by
  refine ⟨fun h ↦ ⟨h 0, h.tail⟩, fun ⟨h₀, hc⟩ i ↦ ?_⟩
  cases i with
  | zero => exact h₀
  | succ i => simpa [Nat.lt_sub_iff_add_lt] using hc i

end TauCeti.ProjectiveLattice
