/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.TensorProduct.CommonOverfield

/-!
# Homomorphisms to fields with the same kernel

Two homomorphisms from a commutative ring `R` to fields have the same kernel, that is, they define
the same point of `Spec R`, exactly when they become equal in a common extension of the two fields.
Both factor through the residue field of this point, so the statement follows from the case of a
field, `RingHom.exists_comp_eq_comp`.

## Main result

* `RingHom.exists_comp_eq_comp_of_ker_eq`: homomorphisms with the same kernel become equal in a
  common field extension.
-/

public section

universe v w

/-- Homomorphisms `f₁ : R →+* K₁` and `f₂ : R →+* K₂` to fields with the same kernel become equal in
a common field extension of `K₁` and `K₂`. -/
theorem RingHom.exists_comp_eq_comp_of_ker_eq {R : Type*} {K₁ : Type v} {K₂ : Type w}
    [CommRing R] [Field K₁] [Field K₂] (f₁ : R →+* K₁) (f₂ : R →+* K₂)
    (h : RingHom.ker f₁ = RingHom.ker f₂) :
    ∃ (Ω : Type max v w) (_ : Field Ω) (j₁ : K₁ →+* Ω) (j₂ : K₂ →+* Ω),
      j₁.comp f₁ = j₂.comp f₂ := by
  have : (RingHom.ker f₁).IsPrime := RingHom.ker_isPrime f₁
  have h₁ : (RingHom.ker f₁).primeCompl ≤ (IsUnit.submonoid K₁).comap f₁ := fun a ha ↦ by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl] using ha
  have h₂ : (RingHom.ker f₁).primeCompl ≤ (IsUnit.submonoid K₂).comap f₂ := fun a ha ↦ by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl, h] using ha
  -- Both homomorphisms factor through the residue field at their kernel.
  obtain ⟨Ω, _, j₁, j₂, hj⟩ := RingHom.exists_comp_eq_comp
    (Ideal.ResidueField.lift _ f₁ le_rfl h₁) (Ideal.ResidueField.lift _ f₂ h.le h₂)
  refine ⟨Ω, ‹_›, j₁, j₂, RingHom.ext fun a ↦ ?_⟩
  simpa using congr($hj (algebraMap R _ a))
