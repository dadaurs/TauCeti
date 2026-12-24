/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import TauCeti.Algebra.Category.CommAlgCat.CosimplicialObject.Basic
public import TauCeti.Algebra.Category.CommAlgCat.TruncatedWittVector

import TauCeti.Algebra.Category.CommAlgCat.CosimplicialObject.WittVector.Exact

/-!
# Witt vectors of length one of a cosimplicial algebra

The Witt vectors of length one of a commutative ring `R` are `R` itself, by
`TruncatedWittVector.oneEquiv`. Let `X` be a cosimplicial commutative `R`-algebra and `M` an
`R`-module. This file identifies the complex with terms `W_1(X n) ⊗ M` over `W_1(R)`, for `M`
regarded as a `W_1(R)`-module, with the complex with terms `X n ⊗[R] M`.

## Main definitions

* `ModuleCat.restrictScalarsWittOne`: `R`-modules, regarded as `W_1(R)`-modules.
* `CommAlgCat.tensorTruncatedWittVectorOneEquiv`: the isomorphisms `S ⊗[R] M ≃ W_1(S) ⊗ M`.
* `CommAlgCat.tensorComplexTruncatedWittVectorOneIso`: the isomorphism of complexes.
-/

public section

open CategoryTheory TensorProduct TruncatedWittVector
open scoped Simplicial

universe u v w

/-- Restriction of scalars along the isomorphism `W_1(R) ≃+* R`, from `R`-modules to
`W_1(R)`-modules. -/
noncomputable abbrev ModuleCat.restrictScalarsWittOne (p : ℕ) [Fact p.Prime] (R : Type u)
    [CommRing R] : ModuleCat.{v} R ⥤ ModuleCat.{v} (TruncatedWittVector p 1 R) :=
  ModuleCat.restrictScalars (oneEquiv p R : TruncatedWittVector p 1 R →+* R)

namespace CommAlgCat

open ModuleCat (restrictScalarsWittOne)

variable (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R]

/-- The isomorphism `W_1(S) ≃+* S` is semilinear for `W_1(R) ≃+* R`. -/
private theorem oneEquiv_smul (S : CommAlgCat.{w} R) (r : TruncatedWittVector p 1 R)
    (x : (truncatedWittVector p 1 R).obj S) :
    oneEquiv p S (r • x : (truncatedWittVector p 1 R).obj S) =
      oneEquiv p R r • oneEquiv p S x := by
  have h : oneEquiv p S (TruncatedWittVector.map 1 (algebraMap R S) r) =
      algebraMap R S (oneEquiv p R r) := by simp
  exact (congrArg (oneEquiv p S) (Algebra.smul_def r x)).trans <|
    (map_mul (oneEquiv p S) _ _).trans <|
      (congrArg (· * oneEquiv p S x) h).trans (Algebra.smul_def _ _).symm

-- The action of `W_1(R)` is defined on `(truncatedWittVector p 1 R).obj S` and not on the ring
-- `W_1(S)`, which is equal to it by definition. The `show` moves the element to the former type.
/-- The isomorphism `S ≃+* W_1(S)` is semilinear for `W_1(R) ≃+* R`. -/
private theorem oneEquiv_symm_smul (S : CommAlgCat.{w} R) (r : TruncatedWittVector p 1 R) (s : S) :
    (oneEquiv p S).symm (oneEquiv p R r • s) =
      r • show (truncatedWittVector p 1 R).obj S from (oneEquiv p S).symm s :=
  (oneEquiv p S).injective <| ((oneEquiv p S).apply_symm_apply _).trans <|
    ((oneEquiv_smul p S r _).trans (congrArg _ ((oneEquiv p S).apply_symm_apply s))).symm

/-- The additive isomorphism between `S ⊗[R] M` and `W_1(S) ⊗ M`. -/
private noncomputable def tensorOneAddEquiv (S : CommAlgCat.{w} R) (M : ModuleCat.{v} R) :
    S ⊗[R] M ≃+ (truncatedWittVector p 1 R).obj S ⊗[TruncatedWittVector p 1 R]
      (restrictScalarsWittOne p R).obj M :=
  letI : Algebra (TruncatedWittVector p 1 R) R := (oneEquiv p R : _ →+* R).toAlgebra
  letI : Module (TruncatedWittVector p 1 R) S := .compHom S (oneEquiv p R : _ →+* R)
  letI M₁ := (restrictScalarsWittOne p R).obj M
  letI : Module R M₁ := M.isModule
  haveI : IsScalarTower (TruncatedWittVector p 1 R) R S := ⟨fun _ _ _ ↦ mul_smul _ _ _⟩
  haveI : IsScalarTower (TruncatedWittVector p 1 R) R M₁ := ⟨fun _ _ _ ↦ mul_smul _ _ _⟩
  haveI : CompatibleSMul (TruncatedWittVector p 1 R) R S M₁ :=
    .of_algebraMap_surjective _ _ (oneEquiv p R).surjective
  letI e : (truncatedWittVector p 1 R).obj S ≃ₗ[TruncatedWittVector p 1 R] S :=
    { (oneEquiv p S : (truncatedWittVector p 1 R).obj S ≃+* S) with
      map_smul' := oneEquiv_smul p S }
  ((equivOfCompatibleSMul (TruncatedWittVector p 1 R) R (TruncatedWittVector p 1 R) S M₁).trans
    (TensorProduct.congr e.symm (.refl _ M₁))).toAddEquiv

private theorem tensorOneAddEquiv_tmul (S : CommAlgCat.{w} R) (M : ModuleCat.{v} R)
    (s : S) (m : M) : tensorOneAddEquiv p S M (s ⊗ₜ[R] m) =
      TensorProduct.mk (TruncatedWittVector p 1 R) ((truncatedWittVector p 1 R).obj S)
        ((restrictScalarsWittOne p R).obj M)
        ((oneEquiv p S).symm s) m :=
  rfl

/-- For a commutative `R`-algebra `S` and an `R`-module `M`, the isomorphism of `W_1(R)`-modules
between `S ⊗[R] M` and `W_1(S) ⊗ M`, given by `W_1(R) = R` and `W_1(S) = S`. -/
noncomputable def tensorTruncatedWittVectorOneEquiv (S : CommAlgCat.{w} R) (M : ModuleCat.{v} R) :
    (restrictScalarsWittOne p R).obj (.of R (S ⊗[R] M)) ≃ₗ[TruncatedWittVector p 1 R]
      (truncatedWittVector p 1 R).obj S ⊗[TruncatedWittVector p 1 R]
        (restrictScalarsWittOne p R).obj M :=
  { tensorOneAddEquiv p S M with
    map_smul' := fun r (x : S ⊗[R] M) ↦ by
      -- The scalar `r` acts on `S ⊗[R] M` through `W_1(R) ≃+* R`.
      change tensorOneAddEquiv p S M (oneEquiv p R r • x) = r • tensorOneAddEquiv p S M x
      induction x with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul s m =>
        rw [smul_tmul', tensorOneAddEquiv_tmul, tensorOneAddEquiv_tmul, oneEquiv_symm_smul]
        exact (smul_tmul' r _ _).symm }

/-- The isomorphism between `S ⊗[R] M` and `W_1(S) ⊗ M` sends `s ⊗ m` to `[s] ⊗ m`, where `[s]` is
the Witt vector of length one with coordinate `s`. -/
theorem tensorTruncatedWittVectorOneEquiv_tmul (S : CommAlgCat.{w} R) (M : ModuleCat.{v} R)
    (s : S) (m : M) : tensorTruncatedWittVectorOneEquiv p S M (s ⊗ₜ[R] m) =
      TensorProduct.mk (TruncatedWittVector p 1 R) ((truncatedWittVector p 1 R).obj S)
        ((restrictScalarsWittOne p R).obj M) ((oneEquiv p S).symm s) m :=
  tensorOneAddEquiv_tmul p S M s m

/-- The isomorphisms `X n ≃+* W_1(X n)` commute with the differentials. -/
private theorem cofaceDifferential_oneEquiv_symm (X : CosimplicialObject (CommAlgCat.{w} R)) (n : ℕ)
    (s : X.obj ⦋n⦌) :
    cofaceDifferential (X ⋙ truncatedWittVector p 1 R) n ((oneEquiv p (X.obj ⦋n⦌)).symm s) =
      (oneEquiv p (X.obj ⦋n + 1⦌)).symm (cofaceDifferential X n s) := by
  have h (i : Fin (n + 2)) : TruncatedWittVector.map 1
      ((X.δ i).hom : X.obj ⦋n⦌ →+* X.obj ⦋n + 1⦌) ((oneEquiv p (X.obj ⦋n⦌)).symm s) =
        (oneEquiv p (X.obj ⦋n + 1⦌)).symm ((X.δ i).hom s) := by
    rw [RingEquiv.eq_symm_apply, oneEquiv_apply, map_coeff, oneEquiv_symm_apply_coeff,
      RingHom.coe_coe]
  refine (cofaceDifferential_truncatedWittVector_apply X 1 n _).trans ?_
  simp only [h, cofaceDifferential_apply, map_sum, map_zsmul]
  -- The two sums agree term by term. The left one is formed in `(truncatedWittVector p 1 R).obj` of
  -- `X (n + 1)` and the right one in the ring `W_1(X (n + 1))`, which are equal by definition.
  rfl

/-- The isomorphisms between `X n ⊗[R] M` and `W_1(X n) ⊗ M` commute with the differentials. -/
private theorem rTensor_cofaceDifferential_tensorOneAddEquiv
    (X : CosimplicialObject (CommAlgCat.{w} R)) (M : ModuleCat.{v} R) (n : ℕ)
    (x : X.obj ⦋n⦌ ⊗[R] M) :
    (cofaceDifferential (X ⋙ truncatedWittVector p 1 R) n).rTensor
        ((restrictScalarsWittOne p R).obj M) (tensorOneAddEquiv p (X.obj ⦋n⦌) M x) =
      tensorOneAddEquiv p (X.obj ⦋n + 1⦌) M ((cofaceDifferential X n).rTensor M x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [LinearMap.rTensor_tmul, tensorOneAddEquiv_tmul, tensorOneAddEquiv_tmul,
      ← cofaceDifferential_oneEquiv_symm]
    exact LinearMap.rTensor_tmul _ _ _ _

/-- The complex of a cosimplicial algebra `X` with coefficients in `M`, regarded as a complex of
`W_1(R)`-modules, is the complex of `W_1(X)` with coefficients in the `W_1(R)`-module `M`. -/
noncomputable def tensorComplexTruncatedWittVectorOneIso (X : CosimplicialObject (CommAlgCat.{w} R))
    (M : ModuleCat.{v} R) :
    ((restrictScalarsWittOne p R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (((tensorComplex R).obj X).obj M) ≅
      ((tensorComplex _).obj (X ⋙ truncatedWittVector p 1 R)).obj
        ((restrictScalarsWittOne p R).obj M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (tensorTruncatedWittVectorOneEquiv p (X.obj ⦋n⦌) M).toModuleIso) fun n k h ↦ by
      obtain rfl : n + 1 = k := h
      refine (congrArg (_ ≫ ·) (tensorComplex_obj_d _ _ n)).trans <|
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)).trans
          (congrArg (fun f ↦ (restrictScalarsWittOne p R).map f ≫ _)
            (tensorComplex_obj_d X M n).symm)
      exact rTensor_cofaceDifferential_tensorOneAddEquiv p X M n x

/-- In each degree, the identification of the complexes is
`CommAlgCat.tensorTruncatedWittVectorOneEquiv`. -/
@[simp]
theorem tensorComplexTruncatedWittVectorOneIso_hom_f (X : CosimplicialObject (CommAlgCat.{w} R))
    (M : ModuleCat.{v} R) (n : ℕ) : (tensorComplexTruncatedWittVectorOneIso p X M).hom.f n =
      ModuleCat.ofHom (tensorTruncatedWittVectorOneEquiv p (X.obj ⦋n⦌) M).toLinearMap :=
  (rfl)

end CommAlgCat
