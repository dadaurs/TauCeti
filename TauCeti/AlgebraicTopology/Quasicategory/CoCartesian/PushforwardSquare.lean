/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# Pushforward of Cartesian edges along squares

Let `p : X ⟶ S` be a map of simplicial sets and `b : Δ[1] ⊗ Δ[1] ⟶ S` a square. We say that
pushforward along `b` preserves Cartesian edges if, for every square in `X` over `b` whose two edges
in the first direction are `p`-coCartesian, the edge in the second direction at the end `1` is
`p`-Cartesian as soon as the one at the end `0` is (`SSet.PushforwardPreservesCartesian`).

If the edges of `b` in the first direction act on the fibres of `p` by functors `f` and `f'`, and
those in the second direction by functors `g` and `g'` in the opposite direction, this is the
base change property that the canonical transformation `f' ∘ g ⟶ g' ∘ f` is an equivalence.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

/-- For every square in `X` over `b` whose edges in the first direction are coCartesian, if the
edge in the second direction at `0` is Cartesian, then so is the one at `1`. -/
def PushforwardPreservesCartesian {X S : SSet.{u}} (p : X ⟶ S) (b : Δ[1] ⊗ Δ[1] ⟶ S) : Prop :=
  ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, σ ≫ p = b →
    (∀ i : Fin 2, (square.edgeFst σ i).IsCoCartesian p) →
      (square.edgeSnd σ 0).IsCartesian p → (square.edgeSnd σ 1).IsCartesian p

end SSet
