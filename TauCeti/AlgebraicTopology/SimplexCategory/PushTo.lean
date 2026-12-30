/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Moving initial vertices forward

For a vertex `c` of `[n]`, the endomorphism `SimplexCategory.pushTo c` of `[n]` sends the elements
before `c` to `c` and fixes the others. Restriction along it replaces the initial part of a simplex
by a degenerate one.
-/

public section

open CategoryTheory

/-- The endomorphism of `[n]` that sends the elements before `c` to `c`. -/
@[expose]
def SimplexCategory.pushTo {n : SimplexCategory} (c : Fin (n.len + 1)) : n ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun j ↦ max c j, fun _ _ h ↦ max_le_max_left c h⟩
