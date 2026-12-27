/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
public import Mathlib.Logic.Small.Defs
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Joins of simplicial sets with small sets of simplices

If the sets of simplices of `K` and `L` are small, then so is the set of simplices of `K ⋆ L`.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet.join

/-- The join of two simplicial sets with small sets of simplices has a small set of simplices. -/
instance small_sigma (K L : SSet.{u}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [Small.{w} (Σ n : ℕ, L _⦋n⦌)] : Small.{w} (Σ n : ℕ, (join K L) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((join K L) _⦋n⦌) := by
    have := small_sigma_stdSimplex.{w, u} 1
    have := small_sigma_stdSimplex.{w, u} n
    have := small_hom.{w} (Δ[n] : SSet.{u}) Δ[1]
    have (p : (Δ[n] : SSet.{u}) ⟶ Δ[1]) := small_sigma_subcomplex.{w} (joinFiber p 0)
    have (p : (Δ[n] : SSet.{u}) ⟶ Δ[1]) := small_sigma_subcomplex.{w} (joinFiber p 1)
    have (p : (Δ[n] : SSet.{u}) ⟶ Δ[1]) := small_hom.{w} (joinFiber p 0 : SSet) K
    have (p : (Δ[n] : SSet.{u}) ⟶ Δ[1]) := small_hom.{w} (joinFiber p 1 : SSet) L
    exact small_of_injective (β := Σ p : (Δ[n] : SSet.{u}) ⟶ Δ[1],
      ((joinFiber p 0 : SSet) ⟶ K) × ((joinFiber p 1 : SSet) ⟶ L))
      (f := fun x ↦ ⟨(objEquiv x).p, (objEquiv x).left, (objEquiv x).right⟩) fun x y h ↦
        objEquiv.injective (by
          dsimp only at h
          generalize objEquiv x = a at h
          generalize objEquiv y = b at h
          cases a
          cases b
          cases h
          rfl)
  infer_instance

end SSet.join
