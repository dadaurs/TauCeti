/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
public import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# The cardinality of the cells of a simplicial set

Let `κ` be a regular cardinal. The cells of a simplicial set with fewer than `κ` nondegenerate
simplices, and the coproducts of their boundaries, have fewer than `κ` nondegenerate simplices.
We also express smallness of a type as a bound for its cardinality, so that results for a bound by
a regular cardinal apply to small types.

## Main results

* `hasCardinalLT_univ_iff`: a type is small if and only if its cardinality is less than
  `Cardinal.univ`.
* `SSet.hasCardinalLT_N_sigma`: coproducts.
* `SSet.relativeCellComplexOfMono.hasCardinalLT_cell`: the cells.
-/

public section

universe w v u

open CategoryTheory Limits Simplicial

/-- A type is `w`-small if and only if its cardinality is less than the cardinality of the
universe. -/
lemma hasCardinalLT_univ_iff {X : Type u} :
    HasCardinalLT X Cardinal.univ.{w, w + 1} ↔ Small.{w} X := by
  rw [Cardinal.small_iff_lift_mk_lt_univ, HasCardinalLT, Cardinal.lift_univ]

instance fact_isRegular_univ : Fact Cardinal.univ.{w, w + 1}.IsRegular :=
  ⟨Cardinal.IsInaccessible.univ.isRegular⟩

namespace SSet

variable {κ : Cardinal.{w}}

/-- A coproduct of fewer than `κ` simplicial sets with fewer than `κ` nondegenerate simplices has
fewer than `κ` nondegenerate simplices. -/
lemma hasCardinalLT_N_sigma [Fact κ.IsRegular] {I : Type u} (hI : HasCardinalLT I κ)
    {X : I → SSet.{u}} (hX : ∀ i, HasCardinalLT (X i).N κ) : HasCardinalLT (∐ X).N κ :=
  hasCardinalLT_N_of_jointly_surjective hI hX (Sigma.ι X) fun n y ↦ by
    obtain ⟨⟨i⟩, x, hx⟩ := Types.jointly_surjective _
      (isColimitOfPreserves ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (Opposite.op ⦋n⦌))
        (coproductIsCoproduct X)) y
    exact ⟨i, x, hx⟩

/-- A simplicial set with a small type of simplices has a small type of nondegenerate
simplices. -/
lemma hasCardinalLT_univ_N (K : SSet.{u}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)] :
    HasCardinalLT K.N Cardinal.univ.{w, w + 1} :=
  hasCardinalLT_univ_iff.2 (small_of_injective (β := Σ n : ℕ, K _⦋n⦌)
    (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦ by
      obtain ⟨n, x, rfl⟩ := x.mk_surjective
      obtain ⟨m, y, rfl⟩ := y.mk_surjective
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl : x = y := Subtype.ext (eq_of_heq h)
      rfl)

/-- There are fewer than `κ` cells in a simplicial set with fewer than `κ` nondegenerate
simplices. -/
lemma relativeCellComplexOfMono.hasCardinalLT_cell {A B : SSet.{u}} (i : A ⟶ B) (n : ℕ)
    (hB : HasCardinalLT B.N κ) : HasCardinalLT (Cell i n) κ :=
  hB.of_injective (fun c ↦ N.mk c.simplex c.nonDegenerate) fun _ _ h ↦
    Cell.ext (sigma_mk_injective (β := fun m : ℕ ↦ B _⦋m⦌)
      (congrArg (fun x : B.N ↦ (⟨x.dim, x.simplex⟩ : Σ m : ℕ, B _⦋m⦌)) h))

end SSet
