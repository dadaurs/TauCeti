/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightedKernel

/-!
# Independent divided products via residue coordinates

An injection from the tensor product of the two residue modules, compatible
with the product generators, and dual coordinates in each factor suffice.
The coefficient ring need not be a field and the index sets may be infinite.
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.Prismatic.Nygaard

variable {K M N V ι κ : Type*} [CommRing K]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup V] [Module K M] [Module K N] [Module K V]

/-- Coordinate functionals on the ambient module for the specified family.
They are only required to separate that family. -/
def HasCoordinates (K : Type*) [CommRing K] [Module K M] (x : ι → M) : Prop :=
  ∀ i, ∃ l : M →ₗ[K] K, l (x i) = 1 ∧ ∀ j, j ≠ i → l (x j) = 0

variable {x : ι → M} {y : κ → N}

theorem HasCoordinates.independent (hx : HasCoordinates K x) : LinearIndependent K x := by
  refine linearIndependent_iff'.mpr ?_
  intro s c h i hi
  obtain ⟨l, hone, hzero⟩ := hx i
  have he := congrArg l h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at he
  · simpa only [map_smul, hone, smul_eq_mul, mul_one] using he
  · intro j _ hj
    rw [map_smul, hzero j hj, smul_zero]

theorem HasCoordinates.tensor (hx : HasCoordinates K x) (hy : HasCoordinates K y) :
    HasCoordinates K (fun z : ι × κ ↦ x z.1 ⊗ₜ[K] y z.2) := by
  rintro ⟨i, j⟩
  obtain ⟨l, hl, hl'⟩ := hx i
  obtain ⟨m, hm, hm'⟩ := hy j
  refine ⟨(TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map l m), ?_, ?_⟩
  · simp [hl, hm]
  · rintro ⟨a, b⟩ hab
    by_cases h : a = i
    · subst a
      have hbj : b ≠ j := fun h' ↦ hab (Prod.ext rfl h')
      simp [hm' b hbj]
    · simp [hl' a h]

/-- Linear independence in a comparison target only requires an injection. -/
theorem HasCoordinates.independent_of_injection (hx : HasCoordinates K x) (f : M →ₗ[K] V)
    (hf : Function.Injective f) (z : ι → V) (hz : ∀ i, f (x i) = z i) :
    LinearIndependent K z := by
  refine linearIndependent_iff'.mpr ?_
  intro s c h
  apply linearIndependent_iff'.mp hx.independent s c
  apply hf
  simpa only [map_zero, map_sum, map_smul, hz] using h

variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
  [Algebra R A] [Algebra R B] [Algebra R D] {r d : D}
  [Algebra K (D ⧸ (span {r} ⊔ span {d}))]

local notation "I" => (span (singleton r) ⊔ span (singleton d))

/-- Independence of the residue products used by `modKernel_tensor_of_weighted`. -/
theorem independent_tensorFamily (g : A ⊗[R] B →ₐ[R] D) (X : ι → A) (Y : κ → B)
    (hx : HasCoordinates K x) (hy : HasCoordinates K y)
    (f : M ⊗[K] N →ₗ[K] D ⧸ (span {r} ⊔ span {d})) (hf : Function.Injective f)
    (hc : ∀ i j, f (x i ⊗ₜ[K] y j) = Ideal.Quotient.mk I (g (X i ⊗ₜ[R] Y j))) :
    LinearIndependent K (fun z ↦ Ideal.Quotient.mk I (tensorFamily g X Y z)) :=
  (hx.tensor hy).independent_of_injection f hf _ (fun z ↦ hc z.1 z.2)

/-- A left inverse on residue modules lets successive tensor products
reuse the dual coordinates. -/
theorem HasCoordinates.of_retraction (hx : HasCoordinates K x) (f : V →ₗ[K] M)
    (z : ι → V) (hz : ∀ i, f (z i) = x i) : HasCoordinates K z := by
  intro i
  obtain ⟨l, hl, hl'⟩ := hx i
  refine ⟨l.comp f, ?_, fun j hj ↦ ?_⟩
  · rw [LinearMap.comp_apply, hz, hl]
  · rw [LinearMap.comp_apply, hz, hl' j hj]

theorem coordinates_tensorFamily (g : A ⊗[R] B →ₐ[R] D) (X : ι → A) (Y : κ → B)
    (hx : HasCoordinates K x) (hy : HasCoordinates K y)
    (f : (D ⧸ (span {r} ⊔ span {d})) →ₗ[K] M ⊗[K] N)
    (hc : ∀ i j, f (Ideal.Quotient.mk I (g (X i ⊗ₜ[R] Y j))) = x i ⊗ₜ[K] y j) :
    HasCoordinates K (fun z ↦ Ideal.Quotient.mk I (tensorFamily g X Y z)) :=
  (hx.tensor hy).of_retraction f _ (fun z ↦ hc z.1 z.2)

end TauCeti.Prismatic.Nygaard
