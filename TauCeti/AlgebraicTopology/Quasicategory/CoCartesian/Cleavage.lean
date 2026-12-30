/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Unital cleavages of coCartesian fibrations

Let `q : X ⟶ B` be a coCartesian fibration. We show that coCartesian lifts can be chosen for
all families of edges of `B` at once, strictly compatibly with a change of the parameter space, and
such that constant families of edges have constant lifts. Such a choice is a *unital cleavage* of
`q`. It amounts to a coCartesian lift of the universal family, which is parametrized by the pairs of
an object `x` of `X` and an arrow of `B` starting at `q x`, extending the given lift on the identity
arrows.

A cleavage gives strict formulas for functors, transformations and homotopies between them which are
defined by coCartesian transport.

## Main definitions

* `SSet.UnitalCleavage q`: unital cleavages of `q : X ⟶ B`.

## Main results

* `SSet.CoCartesianFibration.nonempty_unitalCleavage`: coCartesian fibrations have a unital
  cleavage.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X B : SSet.{u}}

/-- A unital cleavage of `q : X ⟶ B`: a lift of every homotopy `a : W × Δ[1] ⟶ B` along every lift
`y : W ⟶ X` of its initial map, all of whose edges `{w} × Δ[1]` are `q`-coCartesian. The lifts are
strictly natural in `W`, and constant for a constant homotopy. -/
structure UnitalCleavage (q : X ⟶ B) where
  /-- The coCartesian lift of `a` with initial map `y`. -/
  lift {W : SSet.{u}} (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q) : W ⊗ Δ[1] ⟶ X
  ι₀_lift {W : SSet.{u}} (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q) :
    ι₀ ≫ lift y a h = y
  lift_comp {W : SSet.{u}} (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q) :
    lift y a h ≫ q = a
  whiskerRight_lift {W W' : SSet.{u}} (f : W' ⟶ W) (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B)
    (h : ι₀ ≫ a = y ≫ q) :
    f ▷ Δ[1] ≫ lift y a h = lift (f ≫ y) (f ▷ Δ[1] ≫ a) (by simp [← h])
  lift_fst_comp {W : SSet.{u}} (y : W ⟶ X) :
    lift y (fst W Δ[1] ≫ y ≫ q) (by simp) = fst W Δ[1] ≫ y
  isCoCartesian_lift {W : SSet.{u}} (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q)
    (w : W _⦋0⦌) : (Edge.mk' (yonedaEquiv
      (CartesianMonoidalCategory.lift (const w) (𝟙 Δ[1]) ≫ lift y a h))).IsCoCartesian q

namespace UnitalCleavage

attribute [reassoc (attr := simp)] ι₀_lift lift_comp
attribute [reassoc] whiskerRight_lift

end UnitalCleavage

/-- A coCartesian fibration has a unital cleavage. -/
theorem CoCartesianFibration.nonempty_unitalCleavage (q : X ⟶ B) [CoCartesianFibration q]
    [B.Quasicategory] : Nonempty (UnitalCleavage q) := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let Q := pullback q (evalAt z B)
  let u : Q ⊗ Δ[1] ⟶ B := pullback.snd q (evalAt z B) ▷ _ ≫ (β_ _ _).hom ≫ (ihom.ev Δ[1]).app B
  let i : X ⟶ Q := pullback.lift (𝟙 X) (curry (snd _ _ ≫ q)) (by
    rw [curry_evalAt]; simp)
  have hi : i ≫ pullback.fst _ _ = 𝟙 X := pullback.lift_fst _ _ _
  have : Mono i := ⟨fun a b h ↦ by simpa [hi] using h =≫ pullback.fst _ _⟩
  -- The universal property of `Q`.
  have key {W : SSet.{u}} (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q) :
      y ≫ q = curry ((β_ _ _).hom ≫ a) ≫ evalAt z B := by
    rw [curry_evalAt, ← h, ← Category.assoc]
    congr 1
  let c {W : SSet.{u}} (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q) : W ⟶ Q :=
    pullback.lift y (curry ((β_ _ _).hom ≫ a)) (key y a h)
  have hc {W : SSet.{u}} (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q) :
      c y a h ▷ _ ≫ u = a := by
    simp only [c, u, ← comp_whiskerRight_assoc, pullback.lift_snd]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  have hcf {W W' : SSet.{u}} (f : W' ⟶ W) (y : W ⟶ X) (a : W ⊗ Δ[1] ⟶ B) (h : ι₀ ≫ a = y ≫ q) :
      f ≫ c y a h = c (f ≫ y) (f ▷ Δ[1] ≫ a) (by simp [← h]) := by
    refine pullback.hom_ext (by simp [c]) ?_
    simp only [c, Category.assoc, pullback.lift_snd, ← curry_natural_left]
    rw [BraidedCategory.braiding_naturality_right_assoc]
  have hu : ι₀ ≫ u = pullback.fst _ _ ≫ q := by
    rw [pullback.condition, ← curry_uncurry (pullback.snd q (evalAt z B)), curry_evalAt,
      uncurry_eq, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  have hiq {W : SSet.{u}} (y : W ⟶ X) : c y (fst _ Δ[1] ≫ y ≫ q) (by simp) = y ≫ i := by
    refine pullback.hom_ext (by simp [c, i]) ?_
    simp only [c, i, Category.assoc, pullback.lift_snd, ← curry_natural_left]
    congr 1
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := CoCartesianFibration.exists_lift_homotopy_extension q i
    (pullback.fst _ _) u hu (fst _ _) (by simp [hi]) (by
      have h := hc (𝟙 X) (fst _ _ ≫ 𝟙 X ≫ q) (by simp)
      rw [hiq] at h
      simpa using h.symm) (fun x ↦ by
      have := quasicategory_of_innerFibration q
      refine ((Edge.isEquivalence_id x).isCoCartesian q).of_edge_eq ?_
      rw [Edge.mk'_edge, lift_fst, Edge.id_edge, σ_zero_eq_yonedaEquiv_const])
  exact ⟨{
    lift y a h := c y a h ▷ _ ≫ H
    ι₀_lift y a h := by simp [h₂, c]
    lift_comp y a h := by rw [Category.assoc, h₃, hc y a h]
    whiskerRight_lift f y a h := by rw [← comp_whiskerRight_assoc, hcf f y a h]
    lift_fst_comp y := by
      rw [hiq, comp_whiskerRight_assoc, h₁, whiskerRight_fst]
    isCoCartesian_lift y a h w := (h₄ ((c y a h).app _ w)).of_edge_eq (by
      rw [Edge.mk'_edge, Edge.mk'_edge, lift_whiskerRight_assoc, const_comp]) }⟩

end SSet
