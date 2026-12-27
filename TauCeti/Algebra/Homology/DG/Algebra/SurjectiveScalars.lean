/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import Mathlib.Algebra.Algebra.Tower

/-!
# Viewing a differential graded algebra over a quotient of its base

When the scalar action already factors through a surjective base map,
the submodules defining the grading and the differential are linear
over the new scalars. In particular the underlying graded ring and
differential can be kept unchanged.
-/

public noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (h : Function.Surjective (algebraMap R S))

namespace Submodule

variable {M : Type*} [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Reinterpret a submodule over a quotient of the scalars. -/
@[expose] def extendScalarsOfSurjective (P : Submodule R M) : Submodule S M where
  toAddSubmonoid := P.toAddSubmonoid
  smul_mem' s x hx := by
    obtain ⟨r, rfl⟩ := h s
    rw [IsScalarTower.algebraMap_smul]
    exact P.smul_mem _ hx

@[simp] theorem mem_extendScalarsOfSurjective {P : Submodule R M} {x : M} :
    x ∈ P.extendScalarsOfSurjective h ↔ x ∈ P := Iff.rfl

@[simp] theorem restrictScalars_extendScalarsOfSurjective (P : Submodule R M) :
    (P.extendScalarsOfSurjective h).restrictScalars R = P := rfl

@[simp] theorem extendScalarsOfSurjective_restrictScalars (P : Submodule S M) :
    (P.restrictScalars R).extendScalarsOfSurjective h = P := rfl

end Submodule

namespace TauCeti

variable {A : Type*} [Ring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- The same internal grading over a surjective extension of scalars. -/
@[expose] def gradingOfSurjective {ι : Type*} (𝒜 : ι → Submodule R A) :
    ι → Submodule S A :=
  fun i ↦ (𝒜 i).extendScalarsOfSurjective h

@[simp] theorem mem_gradingOfSurjective {ι : Type*} {𝒜 : ι → Submodule R A} {i : ι} {x : A} :
    x ∈ gradingOfSurjective h 𝒜 i ↔ x ∈ 𝒜 i := Iff.rfl

instance {ι : Type*} [DecidableEq ι] [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] :
    GradedAlgebra (gradingOfSurjective h 𝒜) where
  decompose' := DirectSum.Decomposition.decompose' (ℳ := 𝒜)
  left_inv := DirectSum.Decomposition.left_inv (ℳ := 𝒜)
  right_inv := DirectSum.Decomposition.right_inv (ℳ := 𝒜)
  one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem := SetLike.GradedMul.mul_mem (A := 𝒜)

variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- The same differential graded algebra over the new scalars. -/
theorem IsDGAlgebra.extendScalarsOfSurjective (hd : IsDGAlgebra 𝒜 d) :
    IsDGAlgebra (gradingOfSurjective h 𝒜) (d.extendScalarsOfSurjective h) where
  map_mem := fun hx ↦ hd.map_mem hx
  sq_zero := hd.sq_zero
  leibniz := fun hx b ↦ hd.leibniz hx b

variable {B : Type*} [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {e : B →ₗ[R] B}
  {hd : IsDGAlgebra 𝒜 d} {he : IsDGAlgebra ℬ e}

namespace DGAlgHom

/-- Maps of differential graded algebras are unchanged under passage to the quotient
when both actions factor through it. -/
@[expose] def extendScalarsOfSurjective :
    DGAlgHom hd he ≃ DGAlgHom (hd.extendScalarsOfSurjective h)
      (he.extendScalarsOfSurjective h) where
  toFun f :=
    { toAlgHom := AlgHom.extendScalarsOfSurjective h f.toGradedAlgHom.toAlgHom
      map_mem := fun hx ↦ f.map_mem hx
      map_d' := f.map_d }
  invFun f :=
    { toAlgHom := f.toGradedAlgHom.toAlgHom.restrictScalars R
      map_mem := fun hx ↦ f.map_mem hx
      map_d' := f.map_d }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem extendScalarsOfSurjective_apply (f : DGAlgHom hd he) (a : A) :
    extendScalarsOfSurjective h f a = f a := rfl

@[simp] theorem extendScalarsOfSurjective_symm_apply
    (f : DGAlgHom (hd.extendScalarsOfSurjective h) (he.extendScalarsOfSurjective h)) (a : A) :
    (extendScalarsOfSurjective (hd := hd) (he := he) h).symm f a = f a := rfl

end DGAlgHom

end TauCeti
