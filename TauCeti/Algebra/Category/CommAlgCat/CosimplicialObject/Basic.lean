/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# The cochain complex of a cosimplicial algebra with module coefficients

Let `X` be a cosimplicial commutative `R`-algebra. The alternating sum of its cofaces is an
`R`-linear map `X n → X (n + 1)`, the differential `CommAlgCat.cofaceDifferential X n`. For an
`R`-module `M` this file defines the cochain complex with terms `X n ⊗[R] M` and differentials
`d ⊗ M`, as a functor of `X` and `M`. It is augmented by `m ↦ 1 ⊗ m : M → X 0 ⊗[R] M`.

If `M` is flat, exactness of the complex with coefficients in `M` follows from exactness of the
complex of `X` itself, which is a statement on additive maps. This applies to cosimplicial algebras
which are obtained from another one by a functor which is not compatible with the module structures,
such as the Witt vectors.

## Main definitions

* `CommAlgCat.tensorModuleFunctor R`: the functor `(M, S) ↦ S ⊗[R] M` to `R`-modules.
* `CommAlgCat.cofaceDifferential X n`: the alternating sum of the cofaces `X n → X (n + 1)`.
* `CommAlgCat.tensorComplex R`: the functor `(X, M) ↦ (X n ⊗[R] M)ₙ` to cochain complexes.

## Main results

* `CommAlgCat.tensorComplex_obj_d`: the differentials of `X ⊗[R] M` are `d ⊗ M`.
* `CommAlgCat.exact_mk_one_tensorComplex`, `CommAlgCat.exactAt_succ_tensorComplex`: exactness with
  coefficients in a flat module, in degree zero and in positive degrees.
-/

public section

open CategoryTheory AlgebraicTopology TensorProduct
open scoped Simplicial

universe u v w

namespace CommAlgCat

variable {R : Type u} [CommRing R]

variable (R) in
-- The body is exposed so that the values are seen to be tensor products.
/-- The functor sending an `R`-module `M` and a commutative `R`-algebra `S` to the `R`-module
`S ⊗[R] M`. -/
@[expose, simps]
noncomputable def tensorModuleFunctor :
    ModuleCat.{v} R ⥤ CommAlgCat.{w} R ⥤ ModuleCat.{max v w} R where
  obj M :=
    { obj S := .of R (S ⊗[R] M)
      map f := ModuleCat.ofHom (f.hom.toLinearMap.rTensor M) }
  map φ := { app S := ModuleCat.ofHom (φ.hom.lTensor S) }

variable (X : CosimplicialObject (CommAlgCat.{w} R))

/-- The differential of a cosimplicial commutative algebra: the alternating sum of the cofaces, as a
linear map. -/
noncomputable def cofaceDifferential (n : ℕ) : X.obj ⦋n⦌ →ₗ[R] X.obj ⦋n + 1⦌ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.δ i).hom.toLinearMap

/-- The differential of a cosimplicial commutative algebra is the alternating sum of the cofaces. -/
theorem cofaceDifferential_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    cofaceDifferential X n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.δ i).hom x := by
  simp [cofaceDifferential]

/-- The two cofaces of degree zero agree on the image of the base ring. -/
@[simp]
theorem cofaceDifferential_zero_algebraMap (r : R) :
    cofaceDifferential X 0 (algebraMap R (X.obj ⦋0⦌) r) = 0 := by
  simp [cofaceDifferential_apply, Fin.sum_univ_two]

/-- The composition of two successive differentials of a cosimplicial algebra is zero. -/
@[simp]
theorem cofaceDifferential_cofaceDifferential (n : ℕ) (x : X.obj ⦋n⦌) :
    cofaceDifferential X (n + 1) (cofaceDifferential X n x) = 0 := by
  rw [cofaceDifferential_apply]
  simp only [cofaceDifferential_apply X n, map_sum, map_zsmul]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ (X.δ i).hom ((X.δ j).hom x)) fun i j h ↦
      congrArg (fun φ ↦ φ.hom x) (X.δ_comp_δ h)

variable (R) in
-- The body is exposed so that the terms are seen to be the tensor products `X n ⊗[R] M`.
/-- The cochain complex `X 0 ⊗[R] M → X 1 ⊗[R] M → ⋯` of a cosimplicial commutative `R`-algebra
`X` with coefficients in an `R`-module `M`, as a functor of `X` and `M`. -/
@[expose]
noncomputable def tensorComplex : CosimplicialObject (CommAlgCat.{w} R) ⥤
    ModuleCat.{v} R ⥤ CochainComplex (ModuleCat.{max v w} R) ℕ :=
  Functor.whiskeringLeft _ _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj (alternatingCofaceMapComplex _) ⋙
      (Functor.whiskeringLeft _ _ _).obj (tensorModuleFunctor R)

/-- A morphism `α` of cosimplicial algebras acts on the complexes with coefficients in `M` by
`α n ⊗ M` in degree `n`. -/
@[simp]
theorem tensorComplex_map_app_f {X Y : CosimplicialObject (CommAlgCat.{w} R)} (α : X ⟶ Y)
    (M : ModuleCat.{v} R) (n : ℕ) : (((tensorComplex R).map α).app M).f n =
      ModuleCat.ofHom ((α.app ⦋n⦌).hom.toLinearMap.rTensor M) :=
  (rfl)

/-- A homomorphism `φ` of coefficient modules acts on the complex of the cosimplicial algebra `X` by
`X n ⊗ φ` in degree `n`. -/
@[simp]
theorem tensorComplex_obj_map_f {M N : ModuleCat.{v} R} (φ : M ⟶ N) (n : ℕ) :
    (((tensorComplex R).obj X).map φ).f n = ModuleCat.ofHom (φ.hom.lTensor (X.obj ⦋n⦌)) :=
  (rfl)

variable (M : ModuleCat.{v} R)

/-- The differentials of the complex of a cosimplicial algebra `X` with coefficients in `M` are
`d ⊗ M`, where `d` is the alternating sum of the cofaces of `X`. -/
@[simp]
theorem tensorComplex_obj_d (n : ℕ) : (((tensorComplex R).obj X).obj M).d n (n + 1) =
    ModuleCat.ofHom ((cofaceDifferential X n).rTensor M) := by
  refine (AlternatingCofaceMapComplex.obj_d_eq _ n).trans (ModuleCat.hom_ext ?_)
  have h : (cofaceDifferential X n).rTensor M =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.δ i).hom.toLinearMap.rTensor M := by
    simp only [cofaceDifferential, ← LinearMap.coe_rTensorHom, map_sum, map_zsmul]
  simp only [h, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  -- By definition, the cofaces of `X ⊗[R] M` are the cofaces of `X`, tensored with `M`.
  rfl

/-- The differentials of the complex of a cosimplicial algebra `X` with coefficients in `M` on pure
tensors: the cofaces of `X` are applied to the first factor. -/
theorem tensorComplex_obj_d_tmul (n : ℕ) (x : X.obj ⦋n⦌) (m : M) :
    ((((tensorComplex R).obj X).obj M).d n (n + 1)).hom (x ⊗ₜ[R] m) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((X.δ i).hom x ⊗ₜ[R] m) := by
  rw [tensorComplex_obj_d]
  refine (LinearMap.rTensor_tmul M _ m x).trans ?_
  simp only [cofaceDifferential_apply, sum_tmul, smul_tmul']

variable {X}

/-- Let `X` be a cosimplicial commutative `R`-algebra such that the image of `R → X 0` is the kernel
of `X 0 → X 1`, and let `M` be a flat `R`-module. Then the image of `m ↦ 1 ⊗ m : M → X 0 ⊗[R] M` is
the kernel of the differential of degree zero. -/
theorem exact_mk_one_tensorComplex [Module.Flat R M]
    (h : Function.Exact (algebraMap R (X.obj ⦋0⦌)) (cofaceDifferential X 0)) :
    Function.Exact (TensorProduct.mk R (X.obj ⦋0⦌) M 1)
      ((((tensorComplex R).obj X).obj M).d 0 1).hom := by
  rw [tensorComplex_obj_d]
  have h' := Module.Flat.rTensor_exact (f := Algebra.linearMap R (X.obj ⦋0⦌)) M h
  refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := TensorProduct.lid R M) (e₂ := .refl R _)
    (e₃ := .refl R _) (g₁₂ := TensorProduct.mk R (X.obj ⦋0⦌) M 1)
    (g₂₃ := (cofaceDifferential X 0).rTensor M) ?_ rfl).mpr h'
  ext m
  simp

/-- Let `X` be a cosimplicial commutative `R`-algebra whose complex is exact in degree `n + 1`, and
let `M` be a flat `R`-module. Then the complex of `X` with coefficients in `M` is exact in degree
`n + 1`. -/
theorem exactAt_succ_tensorComplex [Module.Flat R M] {n : ℕ}
    (h : Function.Exact (cofaceDifferential X n) (cofaceDifferential X (n + 1))) :
    (((tensorComplex R).obj X).obj M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) ((ComplexShape.up _).prev_eq' rfl)
    ((ComplexShape.up _).next_eq' rfl), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  -- The two arrows of the short complex are the adjacent cochain differentials.
  change Function.Exact ((((tensorComplex R).obj X).obj M).d n (n + 1)).hom
    ((((tensorComplex R).obj X).obj M).d (n + 1) (n + 1 + 1)).hom
  rw [tensorComplex_obj_d, tensorComplex_obj_d]
  exact Module.Flat.rTensor_exact M h

end CommAlgCat
