/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Bilinear maps on extensions of scalars

A map out of a tensor product induces a bilinear map after extending scalars.
Compatibility of this map with semilinear maps into a common ambient ring
can be checked before extension of scalars.
-/

public section

noncomputable section

open scoped TensorProduct ChangeOfRings
open TensorProduct.AlgebraTensorModule

universe u

namespace ModuleCat.ExtendScalars

variable {R : Type*} {D : Type u} [CommRing R] [CommRing D] (a : R →+* D)
  {X Y Z : ModuleCat.{u} R} (t : (X ⊗[R] Y) →ₗ[R] Z)

/-- The bilinear map on extensions of scalars defined by a map out of a tensor product. -/
def bilinear : (extendScalars a).obj X →ₗ[D] (extendScalars a).obj Y →ₗ[D]
    (extendScalars a).obj Z :=
  letI := a.toAlgebra
  (tmulBaseChange R D X Y).compr₂ (t.baseChange D)

@[simp]
theorem bilinear_tmul (s r : D) (x : X) (y : Y) :
    bilinear a t (s ⊗ₜ[R,a] x) (r ⊗ₜ[R,a] y) = (s * r) ⊗ₜ[R,a] t (x ⊗ₜ[R] y) := by
  let := a.toAlgebra
  change t.baseChange D (tmulBaseChange R D X Y (s ⊗ₜ[R] x) (r ⊗ₜ[R] y)) = _
  rw [tmulBaseChange_apply, distribBaseChange_symm_tmul, LinearMap.baseChange_tmul]

@[simp]
theorem bilinear_oneTmul (x : X) (y : Y) :
    bilinear a t (oneTmul a X x) (oneTmul a Y y) = oneTmul a Z (t (x ⊗ₜ[R] y)) := by
  erw [oneTmul_apply, oneTmul_apply, bilinear_tmul a t 1 1 x y, one_mul, oneTmul_apply]

/-- A square involving bilinear maps after extension commutes if it commutes on generators. -/
theorem map_bilinear {W P Q U : Type*} [CommRing W] [AddCommGroup P] [Module W P]
    [AddCommGroup Q] [Module W Q] [AddCommGroup U] [Module W U] (j : D →+* W)
    (b : P →ₗ[W] Q →ₗ[W] U)
    (f : (extendScalars a).obj X →ₛₗ[j] P) (g : (extendScalars a).obj Y →ₛₗ[j] Q)
    (h : (extendScalars a).obj Z →ₛₗ[j] U)
    (ht : ∀ x y, h (oneTmul a Z (t (x ⊗ₜ[R] y))) = b (f (oneTmul a X x)) (g (oneTmul a Y y)))
    (x : (extendScalars a).obj X) (y : (extendScalars a).obj Y) :
    h (bilinear a t x y) = b (f x) (g y) := by
  suffices h₁ : h.comp (bilinear a t x) = (b (f x)).comp g from LinearMap.congr_fun h₁ y
  refine LinearMap.ext_on_range (span_range_oneTmul a Y) fun n ↦ ?_
  have h₂ : h.comp ((bilinear a t).flip (oneTmul a Y n)) = (b.flip (g (oneTmul a Y n))).comp f := by
    refine LinearMap.ext_on_range (span_range_oneTmul a X) fun m ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, bilinear_oneTmul, ht]
  exact LinearMap.congr_fun h₂ x

end ModuleCat.ExtendScalars
