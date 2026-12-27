/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.SurjectiveScalars
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Differential graded algebras annihilated by a base ideal

The algebra need not be commutative. The map from the quotient of
the base still lands in its center by surjectivity of the quotient map.
-/

public noncomputable section

variable {R : Type*} [CommRing R] {I : Ideal R}
  {A : Type*} [Ring A] [Algebra R A] (h : I ≤ RingHom.ker (algebraMap R A))

namespace Ideal.Quotient

/-- An associative algebra as an algebra over the quotient of the scalar ring. -/
@[expose, instance_reducible] def algebraOfLeKer : Algebra (R ⧸ I) A :=
  (lift I (algebraMap R A) (fun _ ha ↦ h ha)).toAlgebra' fun x y ↦ by
    obtain ⟨r, rfl⟩ := mk_surjective x
    exact Algebra.commutes r y

theorem algebraMap_algebraOfLeKer (r : R) :
    letI := algebraOfLeKer h
    algebraMap (R ⧸ I) A (mk I r) = algebraMap R A r := rfl

theorem isScalarTower_algebraOfLeKer :
    letI := algebraOfLeKer h
    IsScalarTower R (R ⧸ I) A :=
  letI := algebraOfLeKer h
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end Ideal.Quotient

namespace TauCeti

variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

theorem quotient_surjective (I : Ideal R) : Function.Surjective (algebraMap R (R ⧸ I)) :=
  Ideal.Quotient.mk_surjective

/-- Descend a differential graded algebra annihilated by an ideal of scalars. -/
theorem IsDGAlgebra.quotientScalars (hd : IsDGAlgebra 𝒜 d) :
    letI := Ideal.Quotient.algebraOfLeKer h
    letI := Ideal.Quotient.isScalarTower_algebraOfLeKer h
    IsDGAlgebra (gradingOfSurjective (quotient_surjective I) 𝒜)
      (d.extendScalarsOfSurjective (quotient_surjective I)) :=
  letI := Ideal.Quotient.algebraOfLeKer h
  letI := Ideal.Quotient.isScalarTower_algebraOfLeKer h
  hd.extendScalarsOfSurjective (quotient_surjective I)

variable {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {e : B →ₗ[R] B} {hd : IsDGAlgebra 𝒜 d} {he : IsDGAlgebra ℬ e}
  (k : I ≤ RingHom.ker (algebraMap R B))

/-- Descent of a morphism between differential graded algebras annihilated by an ideal. -/
@[expose] def DGAlgHom.quotientScalars (f : DGAlgHom hd he) :
    letI := Ideal.Quotient.algebraOfLeKer h
    letI := Ideal.Quotient.algebraOfLeKer k
    DGAlgHom (hd.quotientScalars h) (he.quotientScalars k) :=
  letI := Ideal.Quotient.algebraOfLeKer h
  letI := Ideal.Quotient.algebraOfLeKer k
  letI := Ideal.Quotient.isScalarTower_algebraOfLeKer h
  letI := Ideal.Quotient.isScalarTower_algebraOfLeKer k
  DGAlgHom.extendScalarsOfSurjective (quotient_surjective I) f

@[simp] theorem DGAlgHom.quotientScalars_apply (f : DGAlgHom hd he) (a : A) :
    f.quotientScalars h k a = f a := rfl

theorem DGAlgHom.quotientScalars_bijective_iff (f : DGAlgHom hd he) :
    Function.Bijective (f.quotientScalars h k) ↔ Function.Bijective f := Iff.rfl

end TauCeti
