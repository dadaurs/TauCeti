/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect

/-!
# Products of perfect rings

A product of perfect rings is perfect, since the Frobenius acts on each factor. This is the version
for families of Mathlib's `instPerfectRingProd`.
-/

public section

/-- A product of a family of perfect rings is perfect. -/
instance Pi.perfectRing {ι : Type*} (R : ι → Type*) (p : ℕ) [∀ i, CommMonoid (R i)]
    [∀ i, PerfectRing (R i) p] : PerfectRing (∀ i, R i) p :=
  ⟨.piMap fun _ ↦ PerfectRing.bijective_frobenius⟩
