/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
public import TauCeti.RingTheory.Prismatic.NygaardFlatBaseChange

/-!
# Scalar extension of Nygaard graded pieces

Right exactness transports the graded quotients along any equivariant
algebra map for which two consecutive filtered terms base change.
The formula on pure tensors uses the canonical semilinear graded map.
For a flat Frobenius pushout this yields base change in every degree.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {φ : A →+* A} {ψ : B →+* B} {I : Ideal A} {J : Ideal B}

local notation "ι" => algebraMap A B

variable (hf : (algebraMap A B).comp φ = ψ.comp (algebraMap A B))
  (hJ : I.map (algebraMap A B) ≤ J)

/-- The map on ideals, linear over the source algebra. -/
def filMapLinear (n : ℕ) : fil φ I n →ₗ[A] fil ψ J n where
  toFun := filMap hf hJ n
  map_add' := map_add _
  map_smul' a x := by rw [map_smulₛₗ, IsScalarTower.algebraMap_smul, RingHom.id_apply]

/-- The map on graded quotients, linear over the source algebra. -/
def grMapLinear (n : ℕ) : gr φ I n →ₗ[A] gr ψ J n where
  toFun := grMap hf hJ n
  map_add' := map_add _
  map_smul' a x := by rw [map_smulₛₗ, IsScalarTower.algebraMap_smul, RingHom.id_apply]

@[simp]
theorem grMapLinear_apply (n : ℕ) (x : gr φ I n) :
    grMapLinear hf hJ n x = grMap hf hJ n x := by rfl

private theorem exact_step (φ : A →+* A) (I : Ideal A) (n : ℕ) :
    Function.Exact
      (Submodule.inclusion (show fil φ I (n + 1) ≤ fil φ I n from fil_antitone (Nat.le_succ n)))
      (Submodule.comap (fil φ I n).subtype (fil φ I (n + 1))).mkQ := by
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]

/-- No additional flatness hypothesis is needed to descend a scalar
extension result from adjacent steps to their quotient. -/
theorem isBaseChange_grMapLinear (n : ℕ) (h₁ : IsBaseChange B (filMapLinear hf hJ (n + 1)))
    (h₀ : IsBaseChange B (filMapLinear hf hJ n)) : IsBaseChange B (grMapLinear hf hJ n) := by
  refine IsBaseChange.of_right_exact B _ _ _ ?_ ?_ h₁ h₀ (exact_step φ I n)
    (Submodule.mkQ_surjective _) (exact_step ψ J n) (Submodule.mkQ_surjective _)
  · exact LinearMap.ext fun x ↦ Subtype.ext (by simp only [LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, filMapLinear, LinearMap.coe_mk, AddHom.coe_mk,
      filMap_apply, Submodule.coe_inclusion])
  · exact LinearMap.ext fun x ↦ grMap_mk hf hJ x

variable [Module.Flat A B] (h : IsFrobeniusPushout φ ψ)

theorem isBaseChange_filMapLinear (I : Ideal A) (n : ℕ) :
    IsBaseChange B (filMapLinear h.commutes (show I.map ι ≤ I.map ι from le_rfl) n) := by
  refine IsBaseChange.of_equiv (filBaseChange h I n) fun x ↦ Subtype.ext ?_
  change (filBaseChange h I n (1 ⊗ₜ[A] x) : B) =
    filMap h.commutes (show I.map ι ≤ I.map ι from le_rfl) n x
  rw [filBaseChange_tmul, one_mul, filMap_apply]

/-- Base change for graded pieces under a flat relative Frobenius square. -/
def grBaseChange (I : Ideal A) (n : ℕ) :
    B ⊗[A] gr φ I n ≃ₗ[B] gr ψ (I.map ι) n :=
  (isBaseChange_grMapLinear h.commutes (show I.map ι ≤ I.map ι from le_rfl) n
    (isBaseChange_filMapLinear h I (n + 1)) (isBaseChange_filMapLinear h I n)).equiv

theorem grBaseChange_tmul (I : Ideal A) (n : ℕ) (b : B) (x : gr φ I n) :
    grBaseChange h I n (b ⊗ₜ[A] x) =
      b • grMap h.commutes (show I.map ι ≤ I.map ι from le_rfl) n x := by
  rw [grBaseChange, IsBaseChange.equiv_tmul]
  rfl

/-- Multiplication is preserved on the generators of the tensor products. -/
theorem grMul_grBaseChange_tmul (I : Ideal A) {i j : ℕ} (b c : B)
    (x : gr φ I i) (y : gr φ I j) :
    grMul i j (grBaseChange h I i (b ⊗ₜ[A] x)) (grBaseChange h I j (c ⊗ₜ[A] y)) =
      grBaseChange h I (i + j) ((b * c) ⊗ₜ[A] grMul i j x y) := by
  rw [grBaseChange_tmul, grBaseChange_tmul, grBaseChange_tmul, grMap_grMul,
    map_smul (grMul i j), LinearMap.smul_apply, map_smul, mul_smul]

end TauCeti.Prismatic.Nygaard
