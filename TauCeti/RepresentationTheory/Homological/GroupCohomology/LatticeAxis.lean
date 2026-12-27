/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Int.Defs

/-!
# The exact sequence deleting a coordinate of the integer lattice

The first axis is the infinite cyclic kernel of the map deleting the first
coordinate. We use multiplicative groups for the cohomology functors.
-/

public section

namespace TauCeti.IntegerLattice

open Multiplicative

variable (d : ℕ)

local notation "L[" n "]" => Multiplicative (Fin n → ℤ)

/-- Delete the first coordinate of a lattice point. -/
@[expose] def dropFirst : L[d + 1] →* L[d] where
  toFun x := ofAdd (Fin.tail x.toAdd)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Include the first axis. -/
@[expose] def axis : Multiplicative ℤ →* L[d + 1] where
  toFun x := ofAdd (Fin.cons x.toAdd 0)
  map_one' := by
    apply toAdd.injective
    funext i
    cases i using Fin.cases <;> simp
  map_mul' x y := by
    apply toAdd.injective
    funext i
    cases i using Fin.cases <;> simp

theorem surjective_dropFirst : Function.Surjective (dropFirst d) := by
  intro x
  exact ⟨ofAdd (Fin.cons 0 x.toAdd), congrArg ofAdd (Fin.tail_cons _ _)⟩

theorem injective_axis : Function.Injective (axis d) := by
  intro x y h
  apply toAdd.injective
  simpa [axis] using congrArg (fun z : L[d + 1] ↦ z.toAdd 0) h

theorem range_axis : (axis d).range = (dropFirst d).ker := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact MonoidHom.mem_ker.mpr (congrArg ofAdd (Fin.tail_cons _ _))
  · intro hz
    have h : Fin.tail z.toAdd = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hz)
    refine ⟨ofAdd (z.toAdd 0), congrArg ofAdd ?_⟩
    change Fin.cons (z.toAdd 0) (0 : Fin d → ℤ) = z.toAdd
    rw [← h, Fin.cons_self_tail]

end TauCeti.IntegerLattice
