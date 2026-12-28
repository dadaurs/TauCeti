/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Bilinear

/-!
# Specializing a scalar extension to a coefficient algebra

For compatible maps from a ring to an intermediate ring and a coefficient
algebra, the map on scalar extensions is semilinear in the intermediate ring.
It takes bilinear products to products over the coefficient algebra.
-/

public section

noncomputable section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe u

namespace ModuleCat.ExtendScalars

variable {R : Type*} {D B : Type u} [CommRing R] [CommRing D] [CommRing B] [Algebra R B]
  (c : R →+* D) (j : D →+* B) (hc : algebraMap R B = j.comp c)
  (X : ModuleCat.{u} R)

/-- Apply a compatible coefficient map to the first factor of an extended module. -/
def specialize : (extendScalars c).obj X →ₛₗ[j] (B ⊗[R] X) := by
  let := c.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun a ↦ RingHom.congr_fun hc a
  exact
    { toFun x := cancelBaseChange R D B B X
        (1 ⊗ₜ[D] (extendScalarsAlgebraMapIso (S := D) X).hom x)
      map_add' x y := by rw [map_add, TensorProduct.tmul_add, map_add]
      map_smul' d x := by
        rw [map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← map_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl }

theorem specialize_apply (x : (extendScalars c).obj X) :
    letI := c.toAlgebra
    letI := j.toAlgebra
    haveI : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun a ↦ RingHom.congr_fun hc a
    specialize c j hc X x = cancelBaseChange R D B B X
      (1 ⊗ₜ[D] (extendScalarsAlgebraMapIso (S := D) X).hom x) := (rfl)

@[simp]
theorem specialize_oneTmul (x : X) : specialize c j hc X (oneTmul c X x) = 1 ⊗ₜ[R] x := by
  let := c.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun a ↦ RingHom.congr_fun hc a
  erw [specialize_apply, oneTmul_apply, extendScalarsAlgebraMapIso_hom_tmul,
    cancelBaseChange_tmul, one_smul]

variable {X} {Y Z : ModuleCat.{u} R}

/-- Specialization preserves the bilinear product associated to a tensor map. -/
theorem specialize_bilinear (t : (X ⊗[R] Y) →ₗ[R] Z)
    (x : (extendScalars c).obj X) (y : (extendScalars c).obj Y) :
    specialize c j hc Z (bilinear c t x y) =
      t.baseChange B (tmulBaseChange R B X Y (specialize c j hc X x) (specialize c j hc Y y)) := by
  refine map_bilinear c t j ((tmulBaseChange R B X Y).compr₂ (t.baseChange B))
    (specialize c j hc X) (specialize c j hc Y) (specialize c j hc Z) ?_ x y
  intro m n
  rw [specialize_oneTmul, specialize_oneTmul, specialize_oneTmul, LinearMap.compr₂_apply,
    tmulBaseChange_apply, distribBaseChange_symm_tmul, one_mul, LinearMap.baseChange_tmul]

end ModuleCat.ExtendScalars
