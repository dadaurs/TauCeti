/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure

import TauCeti.RingTheory.Nilpotent.Pi

/-!
# Finite products of `p`-radical ring homomorphisms

A finite product of `p`-radical ring homomorphisms is `p`-radical. The index set has to be finite,
since the exponents needed in the factors need not be bounded.

## Main results

* `IsPRadical.pi`: the product of a finite family of `p`-radical ring homomorphisms is `p`-radical.
-/

public section

/-- A finite product of `p`-radical ring homomorphisms is `p`-radical. -/
theorem IsPRadical.pi {ι : Type*} [Finite ι] {K L : ι → Type*} [∀ j, CommSemiring (K j)]
    [∀ j, CommSemiring (L j)] (i : ∀ j, K j →+* L j) (p : ℕ) [∀ j, IsPRadical (i j) p] :
    IsPRadical (RingHom.pi fun j ↦ (i j).comp (Pi.evalRingHom K j)) p where
  pow_mem' z := by
    cases nonempty_fintype ι
    choose n y hy using fun j ↦ IsPRadical.pow_mem (i j) p (z j)
    refine ⟨Finset.univ.sup n, fun j ↦ y j ^ p ^ (Finset.univ.sup n - n j), funext fun j ↦ ?_⟩
    simp [hy, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ j))]
  ker_le' x hx := by
    have h (j : ι) : x j ∈ pNilradical (K j) p :=
      IsPRadical.ker_le (i j) p (RingHom.mem_ker.mpr (congr_fun (RingHom.mem_ker.mp hx) j))
    by_cases hp : 1 < p
    · simp only [pNilradical_eq_nilradical hp, mem_nilradical] at h ⊢
      exact Pi.isNilpotent_iff.mpr h
    · simp only [pNilradical_eq_bot hp, Ideal.mem_bot] at h ⊢
      exact funext h
