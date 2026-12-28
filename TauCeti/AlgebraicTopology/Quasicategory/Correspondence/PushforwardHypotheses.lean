/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Grid
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Unfurling

/-!
# Pushforward functors with base change

This file states the hypotheses of the construction of functors out of correspondences from
adjoints of pullback functors.

Let `p : X ⟶ C` be a Cartesian fibration, with pullback functors `f^*`, and let `I` be a class of
edges of `C`. The condition `SSet.HasExceptionalPushforward p I` says that `j^*` has a left adjoint
`j_!` for `j` in `I`, compatible with base change. The unfurling of `p` along the tautological map
`Tw(corr C I) ⟶ C` is then a coCartesian fibration `q` over the correspondences `corr C I`, in which
a span `x ⟵ z ⟶ y` acts by `j_! f^*`.

Let `q : U ⟶ corr C I` be a coCartesian fibration and `P` a second class of edges of `C`. The
condition `SSet.HasProperPushforward hI q P` says that `f^*` has a right adjoint `f_*` for `f` in
`P`, that these right adjoints are compatible with pullback, and that they are compatible with `j_!`
for `j` in `I`. In terms of `q`: the correspondence with first leg `f` and trivial second leg has
Cartesian lifts, and pushforward along the other two directions preserves them.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

variable {X U C : SSet.{u}}

/-- The edges in `I` have `p`-coCartesian lifts, and pushforward along them commutes with base
change. If `p` is a Cartesian fibration, this says that the pullback functors along the edges in `I`
have left adjoints which satisfy base change. -/
structure HasExceptionalPushforward (p : X ⟶ C) (I : Set (C _⦋1⦌)) : Prop where
  /-- Edges in `I` have coCartesian lifts with any given source. -/
  exists_isCoCartesian_lift {c d : C _⦋0⦌} (e : C.Edge c d) (he : e.edge ∈ I) (x : X _⦋0⦌)
    (hx : p.app _ x = c) :
    ∃ (y : X _⦋0⦌) (f : X.Edge x y), p.app _ f.edge = e.edge ∧ f.IsCoCartesian p
  /-- Pushforward along edges in `I` commutes with base change. -/
  baseChange {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (h : (square.edgeFst σ 1).edge ∈ I) :
    PushforwardPreservesCartesian p σ

namespace corr

/-- Barwick's unfurling of `p : X ⟶ C` over the correspondences in `C`. An edge is a span in `X`
whose first leg is `p`-Cartesian and whose second leg lies over `I`. -/
abbrev unfurl (p : X ⟶ C) (I : Set (C _⦋1⦌)) : SSet.{u} :=
  unfurling p (toTwistedArrow (𝟙 (corr C I)))

/-- The projection of the unfurling to the correspondences. -/
abbrev unfurlProj (p : X ⟶ C) (I : Set (C _⦋1⦌)) : unfurl p I ⟶ corr C I :=
  unfurling.proj p (toTwistedArrow (𝟙 (corr C I)))

end corr

variable [Quasicategory C] {I : Set (C _⦋1⦌)}

/-- The correspondences whose first leg is an edge in `P` and whose second leg is trivial have
`q`-Cartesian lifts, which are preserved by pushforward along correspondences of the same kind for
arbitrary edges, and along correspondences whose second leg is in `I` and whose first leg is trivial.
If `q` is a coCartesian fibration, this says that the pullback functors along edges in `P` have right
adjoints which satisfy base change and commute with the pushforward functors for `I`. -/
structure HasProperPushforward (hI : IsGeometricSetup C I) (q : U ⟶ corr C I)
    (P : Set (C _⦋1⦌)) : Prop where
  /-- Backward edges in `P` have Cartesian lifts with any given target. -/
  exists_isCartesian_lift {c d : C.op _⦋0⦌} (e : C.op.Edge c d) (he : opObjEquiv e.edge ∈ P)
    (y : U _⦋0⦌) (hy : q.app _ y = (corr.contravariant hI).app _ d) :
    ∃ (x : U _⦋0⦌) (f : U.Edge x y),
      q.app _ f.edge = (corr.contravariant hI).app _ e.edge ∧ f.IsCartesian q
  /-- The right adjoints of the pullback functors along edges in `P` satisfy base change. -/
  baseChange {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (h : (square.edgeSnd σ 1).edge ∈ P) :
    PushforwardPreservesCartesian q (corr.contravariantSquare hI σ)
  /-- The right adjoints of the pullback functors along edges in `P` commute with pushforward along
  edges in `I`. -/
  comm {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (h : (square.edgeFst σ 1).edge ∈ I)
    (h' : (square.edgeSnd σ 1).edge ∈ P) :
    PushforwardPreservesCartesian q (corr.mixedSquare hI hσ h)

end SSet
