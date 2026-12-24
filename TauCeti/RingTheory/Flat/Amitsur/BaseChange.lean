/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RingTheory.Flat.Amitsur.Complex

/-!
# Base change of the Amitsur complex

Let `S` be a commutative `R`-algebra and `M` an `R`-module, let `R'` be a commutative `R`-algebra,
and let `S'` and `M'` be base changes of `S` and `M` to `R'`. This file identifies the base change
to `R'` of the Amitsur complex of `S` with coefficients in `M` with the Amitsur complex of the
`R'`-algebra `S'` with coefficients in `M'`.

The base changes are given by the predicates `Algebra.IsPushout R R' S S'` and `IsBaseChange R' f`
for a linear map `f : M →ₗ[R] M'`, so that the result applies to localizations. For `d : R` one can
take `R' = R[1/d]`, `S' = S[1/d]` and `M' = M[1/d]`, by `Algebra.isPushout_of_isLocalization` (up
to `Algebra.IsPushout.symm`) and `IsLocalizedModule.isBaseChange`. Then it says that the
localization at `d` of the Amitsur complex of `S` over `R` is the Amitsur complex of `S[1/d]` over
`R[1/d]`.

## Main definitions

* `TauCeti.Amitsur.cochainBaseChangeEquiv`: the isomorphisms between the terms.

## Main results

* `TauCeti.Amitsur.cochainBaseChangeEquiv_differential`: they commute with the differentials.
* `TauCeti.Amitsur.cochainBaseChangeEquiv_augmentation`: they commute with the augmentations.
-/

public section

open TensorProduct

namespace TauCeti.Amitsur

universe u u' v v' w w'

variable {R : Type u} [CommRing R] {R' : Type u'} [CommRing R'] [Algebra R R']
  (S : Type v) [CommRing S] [Algebra R S] (S' : Type v') [CommRing S'] [Algebra R' S']
  [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
  [Algebra.IsPushout R R' S S']
  {M : Type w} [AddCommGroup M] [Module R M] {M' : Type w'} [AddCommGroup M'] [Module R' M']
  [Module R M'] [IsScalarTower R R' M'] {f : M →ₗ[R] M'}

section Step

variable {X : Type*} [AddCommGroup X] [Module R X] {X' : Type*} [AddCommGroup X'] [Module R' X']

/-- An isomorphism from `R' ⊗[R] X` to `X'` induces one from `R' ⊗[R] (S ⊗[R] X)` to
`S' ⊗[R'] X'`. -/
private noncomputable def tensorBaseChangeEquiv (e : R' ⊗[R] X ≃ₗ[R'] X') :
    R' ⊗[R] (S ⊗[R] X) ≃ₗ[R'] S' ⊗[R'] X' :=
  AlgebraTensorModule.distribBaseChange R R' S X ≪≫ₗ
    TensorProduct.congr (Algebra.IsPushout.equiv R R' S S').toLinearEquiv e

private theorem tensorBaseChangeEquiv_one_tmul (e : R' ⊗[R] X ≃ₗ[R'] X') (s : S) (x : X) :
    tensorBaseChangeEquiv S S' e (1 ⊗ₜ (s ⊗ₜ x)) = algebraMap S S' s ⊗ₜ e (1 ⊗ₜ x) := by
  simp [tensorBaseChangeEquiv, Algebra.IsPushout.equiv_tmul]

end Step

/-- The base change to `R'` of the Amitsur cochains of `S` with coefficients in `M`, as the Amitsur
cochains of the base change `S'` of `S` with coefficients in the base change `M'` of `M`. -/
noncomputable def cochainBaseChangeEquiv (hf : IsBaseChange R' f) :
    (n : ℕ) → R' ⊗[R] cochain (R := R) S M n ≃ₗ[R'] cochain (R := R') S' M' n
  | 0 => tensorBaseChangeEquiv S S' hf.equiv
  | n + 1 => tensorBaseChangeEquiv S S' (cochainBaseChangeEquiv hf n)

/-- The base change of cochains in degree zero, on pure tensors. -/
@[simp]
theorem cochainBaseChangeEquiv_zero_one_tmul (hf : IsBaseChange R' f) (s : S) (m : M) :
    cochainBaseChangeEquiv S S' hf 0 (1 ⊗ₜ (s ⊗ₜ m)) = algebraMap S S' s ⊗ₜ f m := by
  simp [cochainBaseChangeEquiv, tensorBaseChangeEquiv_one_tmul, hf.equiv_tmul]

/-- The base change of cochains in positive degree, on pure tensors. -/
@[simp]
theorem cochainBaseChangeEquiv_succ_one_tmul (hf : IsBaseChange R' f) (n : ℕ) (s : S)
    (x : cochain (R := R) S M n) :
    cochainBaseChangeEquiv S S' hf (n + 1) (1 ⊗ₜ (s ⊗ₜ x)) =
      algebraMap S S' s ⊗ₜ cochainBaseChangeEquiv S S' hf n (1 ⊗ₜ x) :=
  tensorBaseChangeEquiv_one_tmul S S' _ s x

/-- The base change of cochains commutes with the augmentations `m ↦ 1 ⊗ m`. -/
theorem cochainBaseChangeEquiv_augmentation (hf : IsBaseChange R' f) :
    (cochainBaseChangeEquiv S S' hf 0).toLinearMap ∘ₗ (TensorProduct.mk R S M 1).baseChange R' =
      TensorProduct.mk R' S' M' 1 ∘ₗ hf.equiv.toLinearMap := by
  ext m
  simpa [hf.equiv_tmul] using cochainBaseChangeEquiv_zero_one_tmul S S' hf 1 m

/-- The base change of cochains on differences. It is stated for a general degree `n`, because
`rw [tmul_sub]` fails where the term of the complex has been unfolded to a tensor product. -/
private theorem cochainBaseChangeEquiv_one_tmul_sub (hf : IsBaseChange R' f) (n : ℕ)
    (y z : cochain (R := R) S M n) :
    cochainBaseChangeEquiv S S' hf n (1 ⊗ₜ (y - z)) =
      cochainBaseChangeEquiv S S' hf n (1 ⊗ₜ y) - cochainBaseChangeEquiv S S' hf n (1 ⊗ₜ z) := by
  rw [tmul_sub, map_sub]

/-- The base change of cochains commutes with the differential of degree zero, on pure tensors. -/
private theorem cochainBaseChangeEquiv_differential_zero_one_tmul (hf : IsBaseChange R' f) (s : S)
    (m : M) :
    cochainBaseChangeEquiv S S' hf 1 (1 ⊗ₜ differential (R := R) S M 0 (s ⊗ₜ m)) =
      differential (R := R') S' M' 0 (cochainBaseChangeEquiv S S' hf 0 (1 ⊗ₜ (s ⊗ₜ m))) := by
  have h := cochainBaseChangeEquiv_succ_one_tmul S S' hf 0
  rw [cochainBaseChangeEquiv_zero_one_tmul, differential_zero, differential_zero,
    LinearMap.neg_apply, LinearMap.neg_apply, d₀_tmul, d₀_tmul, neg_sub, neg_sub]
  refine (cochainBaseChangeEquiv_one_tmul_sub S S' hf 1 _ _).trans ?_
  refine congrArg₂ (· - ·) ((h 1 _).trans ?_) ((h s _).trans ?_)
  · rw [map_one, cochainBaseChangeEquiv_zero_one_tmul]
  · rw [cochainBaseChangeEquiv_zero_one_tmul, map_one]

/-- If the base change of cochains commutes with the differential of degree `n`, then it commutes
with the differential of degree `n + 1`, on pure tensors. -/
private theorem cochainBaseChangeEquiv_differential_succ_one_tmul (hf : IsBaseChange R' f) (n : ℕ)
    (s : S) (x : cochain (R := R) S M n)
    (ih : cochainBaseChangeEquiv S S' hf (n + 1) (1 ⊗ₜ differential (R := R) S M n x) =
      differential (R := R') S' M' n (cochainBaseChangeEquiv S S' hf n (1 ⊗ₜ x))) :
    cochainBaseChangeEquiv S S' hf (n + 2) (1 ⊗ₜ differential (R := R) S M (n + 1) (s ⊗ₜ x)) =
      differential (R := R') S' M' (n + 1)
        (cochainBaseChangeEquiv S S' hf (n + 1) (1 ⊗ₜ (s ⊗ₜ x))) := by
  have h := cochainBaseChangeEquiv_succ_one_tmul S S' hf (n + 1)
  rw [cochainBaseChangeEquiv_succ_one_tmul, differential_succ_tmul, differential_succ_tmul]
  refine (cochainBaseChangeEquiv_one_tmul_sub S S' hf (n + 2) _ _).trans ?_
  refine congrArg₂ (· - ·) ((h 1 _).trans ?_) ((h s _).trans ?_)
  · rw [map_one, cochainBaseChangeEquiv_succ_one_tmul]
  · rw [ih]

/-- The base change of cochains commutes with the differentials. -/
theorem cochainBaseChangeEquiv_differential (hf : IsBaseChange R' f) (n : ℕ) :
    (cochainBaseChangeEquiv S S' hf (n + 1)).toLinearMap ∘ₗ
        (differential (R := R) S M n).baseChange R' =
      differential (R := R') S' M' n ∘ₗ (cochainBaseChangeEquiv S S' hf n).toLinearMap := by
  induction n with
  | zero =>
    ext s m
    exact cochainBaseChangeEquiv_differential_zero_one_tmul S S' hf s m
  | succ n ih =>
    ext s x
    exact cochainBaseChangeEquiv_differential_succ_one_tmul S S' hf n s x
      (DFunLike.congr_fun ih (1 ⊗ₜ x))

end TauCeti.Amitsur
