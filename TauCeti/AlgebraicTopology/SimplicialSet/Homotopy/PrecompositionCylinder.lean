/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Precomposition with a homotopy

Let `h : S ⊗ Δ[1] ⟶ T` be a homotopy between maps `f` and `g`. For a family `u : Y ⟶ Fun(T, C)`
the restrictions of `u` along `f` and `g` are joined by a homotopy `Y ⊗ Δ[1] ⟶ Fun(S, C)`
(`SSet.precompCylinder`). It is constant where `h` is, and its value at vertices of `Y` and `S` is
the image of an edge of `T`.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

variable {R S T Y C : SSet.{u}} (h : S ⊗ Δ[1] ⟶ T) (u : Y ⟶ (ihom T).obj C)

/-- The homotopy between restrictions of a family `u : Y ⟶ Fun(T, C)` given by a homotopy
between maps to `T`. -/
noncomputable def precompCylinder : Y ⊗ Δ[1] ⟶ (ihom S).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ uncurry u)

lemma comp_precompCylinder {Z : SSet.{u}} (a : Z ⟶ Y ⊗ Δ[1]) :
    a ≫ precompCylinder h u = curry (lift (lift (fst _ _) (snd _ _ ≫ a ≫ snd _ _) ≫ h)
      (snd _ _ ≫ a ≫ fst _ _) ≫ uncurry u) := by
  rw [precompCylinder, ← curry_natural_left, comp_lift_assoc, comp_lift_assoc]
  simp

/-- Restricting the homotopy along a map `k` restricts the cylinder along `k`. -/
lemma precompCylinder_pre_app (k : R ⟶ S) :
    precompCylinder h u ≫ (pre k).app C = precompCylinder (k ▷ Δ[1] ≫ h) u := by
  rw [precompCylinder, precompCylinder, curry_pre_app, comp_lift_assoc, comp_lift_assoc]
  congr 3

/-- Precomposition with a constant homotopy is constant. -/
lemma precompCylinder_fst_comp (k : S ⟶ T) :
    precompCylinder (fst _ _ ≫ k) u = fst _ _ ≫ u ≫ (pre k).app C := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, precompCylinder, uncurry_curry,
    lift_fst_assoc]
  rw [← Category.assoc]
  congr 1

/-- The homotopy starts at the restriction along the start of `h`. -/
lemma ι₀_precompCylinder : ι₀ ≫ precompCylinder h u = u ≫ (pre (ι₀ ≫ h)).app C := by
  apply uncurry_injective
  rw [uncurry_pre_app, comp_precompCylinder, uncurry_curry]
  congr 1

/-- The homotopy ends at the restriction along the end of `h`. -/
lemma ι₁_precompCylinder : ι₁ ≫ precompCylinder h u = u ≫ (pre (ι₁ ≫ h)).app C := by
  apply uncurry_injective
  rw [uncurry_pre_app, comp_precompCylinder, uncurry_curry]
  congr 1

/-- The value of the homotopy at a vertex `y` of `Y` and a vertex `s` of `S` is the image under
`u y` of the edge of `T` given by `h` at `s`. -/
lemma precompCylinder_evalAt (y : Y _⦋0⦌) (s : S _⦋0⦌) :
    lift (const y) (𝟙 Δ[1]) ≫ precompCylinder h u ≫ evalAt s C =
      lift (const s) (𝟙 Δ[1]) ≫ h ≫ ihomObj₀Equiv T C (u.app _ y) := by
  rw [← Category.assoc, comp_precompCylinder, curry_evalAt, ihomObj₀Equiv_app,
    comp_lift_assoc, comp_lift_assoc, comp_lift_assoc]
  simp [comp_lift_assoc]

end SSet
