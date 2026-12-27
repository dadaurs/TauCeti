/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.HasCardinalLT
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join

/-!
# The initial vertex of the infinite spine

The inclusion of the vertex `0` into the infinite spine `0 ⟶ 1 ⟶ 2 ⟶ ⋯` is left anodyne
(`SSet.infiniteSpine.leftAnodyneExtensions_inl_edge_zero`): a left fibration lifts a sequence of
composable edges one edge at a time, once a lift of the first vertex is given. The infinite spine
is countable, so it has fewer than `κ` nondegenerate simplices for every uncountable cardinal `κ`
(`SSet.infiniteSpine.hasCardinalLT_N`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.6, for the infinite spine.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet.infiniteSpine

/-- The inclusion of the initial vertex into the infinite spine is left anodyne. -/
lemma leftAnodyneExtensions_inl_edge_zero :
    leftAnodyneExtensions (join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ edge 0) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro X S p hp
  have : LeftFibration p := ⟨hp⟩
  refine ⟨fun {x b} sq ↦ ?_⟩
  -- Lift each edge along `p` with prescribed source.
  have h (n : ℕ) (y : {y : Δ[0] ⟶ X // y ≫ p = join.inl _ _ ≫ edge n ≫ b}) :
      ∃ e : join (Δ[0] : SSet.{u}) Δ[0] ⟶ X, join.inl _ _ ≫ e = y ∧ e ≫ p = edge n ≫ b := by
    have := (join.leftAnodyneExtensions_inl (Δ[0] : SSet.{u})).hasLiftingProperty p
    have sq : CommSq y.val (join.inl _ _) p (edge n ≫ b) := ⟨y.property⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose e he he' using h
  let y (n : ℕ) : {y : Δ[0] ⟶ X // y ≫ p = join.inl _ _ ≫ edge n ≫ b} :=
    Nat.rec ⟨x, by rw [sq.w, Category.assoc]⟩ (fun n y ↦ ⟨join.inr _ _ ≫ e n y, by
      rw [Category.assoc, he', inr_edge_assoc]⟩) n
  refine ⟨⟨desc (fun n ↦ e n (y n)) fun n ↦ (he (n + 1) (y (n + 1))).symm, ?_, ?_⟩⟩
  · rw [Category.assoc, edge_desc, he]
    rfl
  · refine infiniteSpine.hom_ext fun n ↦ ?_
    rw [edge_desc_assoc, he']

/-- The infinite spine has fewer than `κ` nondegenerate simplices if `κ` is uncountable. -/
lemma hasCardinalLT_N {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 < κ) :
    HasCardinalLT infiniteSpine.{u}.N κ := by
  have : Countable infiniteSpine.{u}.N :=
    Function.Injective.countable (β := Σ n : ℕ, infiniteSpine.{u} _⦋n⦌)
      (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦ by
        obtain ⟨n, x, rfl⟩ := x.mk_surjective
        obtain ⟨m, y, rfl⟩ := y.mk_surjective
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl : x = y := Subtype.ext (eq_of_heq h)
        rfl
  exact lt_of_le_of_lt (Cardinal.lift_le.2 Cardinal.mk_le_aleph0)
    (by simpa using hκ)

end SSet.infiniteSpine
