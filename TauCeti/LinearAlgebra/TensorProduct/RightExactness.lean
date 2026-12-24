/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Right exactness of the tensor product for squares of modules

Four homomorphisms of modules `i₁ : M → N₁`, `i₂ : M → N₂`, `j₁ : N₁ → P` and `j₂ : N₂ → P` give a
sequence `M → N₁ × N₂ → P → 0` with maps `i₁.prod i₂` and `j₁.coprod j₂`. If it is exact, so is the
sequence obtained in the same way from the four homomorphisms tensored with a module `Q`. For a
commutative square, the difference map on `N₁ × N₂` is obtained by taking `-j₂` for the last map.

* `LinearMap.coprod_rTensor_surjective`: exactness at `P ⊗ Q`.
* `Function.Exact.prod_rTensor_coprod_rTensor`: exactness at `(N₁ ⊗ Q) × (N₂ ⊗ Q)`.
-/

public section

open TensorProduct

section Semiring

variable {R N₁ N₂ P : Type*} [CommSemiring R] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [AddCommMonoid P] [Module R N₁] [Module R N₂] [Module R P] (Q : Type*) [AddCommMonoid Q]
  [Module R Q]

private theorem LinearMap.coprod_rTensor_comp_prodLeft (j₁ : N₁ →ₗ[R] P) (j₂ : N₂ →ₗ[R] P) :
    (j₁.rTensor Q).coprod (j₂.rTensor Q) ∘ₗ (TensorProduct.prodLeft R R N₁ N₂ Q).toLinearMap =
      (LinearEquiv.refl R (P ⊗[R] Q)).toLinearMap ∘ₗ (j₁.coprod j₂).rTensor Q :=
  TensorProduct.ext' fun ⟨_, _⟩ _ ↦ by simp [add_tmul]

/-- If `N₁ × N₂ → P` is surjective, so is `(N₁ ⊗ Q) × (N₂ ⊗ Q) → P ⊗ Q`. -/
theorem LinearMap.coprod_rTensor_surjective {j₁ : N₁ →ₗ[R] P} {j₂ : N₂ →ₗ[R] P}
    (hj : Function.Surjective (j₁.coprod j₂)) :
    Function.Surjective ((j₁.rTensor Q).coprod (j₂.rTensor Q)) := fun y ↦ by
  obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective Q hj y
  exact ⟨_, LinearMap.congr_fun (coprod_rTensor_comp_prodLeft Q j₁ j₂) x⟩

end Semiring

/-- If `M → N₁ × N₂ → P → 0` is exact, then `M ⊗ Q → (N₁ ⊗ Q) × (N₂ ⊗ Q) → P ⊗ Q` is exact. -/
theorem Function.Exact.prod_rTensor_coprod_rTensor {R M N₁ N₂ P : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup P] [Module R M]
    [Module R N₁] [Module R N₂] [Module R P] (Q : Type*) [AddCommGroup Q] [Module R Q]
    {i₁ : M →ₗ[R] N₁} {i₂ : M →ₗ[R] N₂}
    {j₁ : N₁ →ₗ[R] P} {j₂ : N₂ →ₗ[R] P} (h : Function.Exact (i₁.prod i₂) (j₁.coprod j₂))
    (hj : Function.Surjective (j₁.coprod j₂)) :
    Function.Exact ((i₁.rTensor Q).prod (i₂.rTensor Q)) ((j₁.rTensor Q).coprod (j₂.rTensor Q)) := by
  have hi : (i₁.rTensor Q).prod (i₂.rTensor Q) ∘ₗ (LinearEquiv.refl R (M ⊗[R] Q)).toLinearMap =
      (TensorProduct.prodLeft R R N₁ N₂ Q).toLinearMap ∘ₗ (i₁.prod i₂).rTensor Q :=
    TensorProduct.ext' fun x q ↦ by simp
  exact (Function.Exact.iff_of_ladder_linearEquiv hi
    (LinearMap.coprod_rTensor_comp_prodLeft Q j₁ j₂)).mpr (rTensor_exact Q h hj)
