/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Amitsur.Indexed

/-!
# The Amitsur complex on tensor powers of the algebra

Let `S` be a commutative `R`-algebra and `M` an `R`-module. In the coordinates of
`TauCeti.Amitsur.indexedTensorEquiv` the terms of the Amitsur complex of `M` are the modules
`S^{⊗ (n + 1)} ⊗ M`, and its differentials are `d ⊗ M`, where
`d = TauCeti.Amitsur.tensorPowerDifferential S n` is the differential of the tensor powers of `S`.
So exactness for the coefficients `M` is a statement on the complex of the tensor powers, tensored
with `M`. If `M` is flat, it follows from exactness of the complex of tensor powers.

## Main results

* `TauCeti.Amitsur.tensorPowerDifferential_comp`: the tensor powers form a complex.
* `TauCeti.Amitsur.exact_differential_iff_rTensor`: exactness with coefficients in `M` is exactness
  of the complex of the tensor powers, tensored with `M`.
-/

public section

open TensorProduct

namespace TauCeti.Amitsur

universe u v w

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]

/-- The composition of two successive differentials of the tensor powers is zero. -/
@[simp]
theorem tensorPowerDifferential_comp (n : ℕ) :
    tensorPowerDifferential (R := R) S (n + 1) ∘ₗ tensorPowerDifferential (R := R) S n = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := (tensorPowerEquiv (R := R) S n).surjective x
  rw [LinearMap.comp_apply, ← tensorPowerEquiv_differential, ← tensorPowerEquiv_differential,
    ← LinearMap.comp_apply, differential_comp, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

variable (M : Type w) [AddCommGroup M] [Module R M]

/-- The Amitsur differential on `S^{⊗ (n + 1)} ⊗ M` is the differential of the tensor powers of `S`,
tensored with `M`. -/
theorem indexedDifferential_eq_rTensor (n : ℕ) :
    indexedDifferential (R := R) S M n = (tensorPowerDifferential (R := R) S n).rTensor M := by
  ext a m
  have h := indexedTensorEquiv_differential (R := R) S M n (pureCochain S M n a m)
  rw [indexedTensorEquiv_pureCochain, differential_pureCochain, map_sum] at h
  simp only [LinearMap.compMultilinearMap_apply, AlgebraTensorModule.curry_apply, curry_apply,
    LinearMap.restrictScalars_self, LinearMap.rTensor_tmul, ← h, tensorPowerDifferential_apply,
    PiTensorProduct.insertUnit_tprod, sum_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, indexedTensorEquiv_pureCochain]
  exact (map_zsmul ((TensorProduct.mk R _ M).flip m) _ _).symm

/-- The Amitsur complex of `S` with coefficients in `M` is exact in a positive degree if and only if
the complex of the tensor powers of `S`, tensored with `M`, is exact there. -/
theorem exact_differential_iff_rTensor (n : ℕ) :
    Function.Exact (differential (R := R) S M n) (differential (R := R) S M (n + 1)) ↔
      Function.Exact ((tensorPowerDifferential (R := R) S n).rTensor M)
        ((tensorPowerDifferential (R := R) S (n + 1)).rTensor M) := by
  have h (n : ℕ) : (tensorPowerDifferential (R := R) S n).rTensor M ∘ₗ
      (indexedTensorEquiv (R := R) S M n).toLinearMap =
        (indexedTensorEquiv (R := R) S M (n + 1)).toLinearMap ∘ₗ differential (R := R) S M n :=
    LinearMap.ext fun x ↦ by
      rw [← indexedDifferential_eq_rTensor]
      exact (indexedTensorEquiv_differential (R := R) S M n x).symm
  exact (Function.Exact.iff_of_ladder_linearEquiv (h n) (h (n + 1))).symm

end TauCeti.Amitsur
