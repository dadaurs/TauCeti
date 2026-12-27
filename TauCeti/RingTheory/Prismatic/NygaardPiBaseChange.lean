/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Pi
public import TauCeti.RingTheory.Prismatic.NygaardGrBaseChange
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Finite split base change of Nygaard graded pieces

Finite products of copies of a delta-ring have invertible relative
Frobenius, without any perfectness condition on the ring. Consequently
both the steps and the graded pieces extend along the diagonal.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open TensorProduct DeltaRing

variable (κ : Type*) [Finite κ] {A : Type*} [CommRing A]

private theorem exists_pi_equiv (A T : Type*) [CommRing A] [CommRing T] [Algebra A T] :
    ∃ e : (κ → A) ⊗[A] T ≃+* (κ → T),
      ∀ b t i, e (b ⊗ₜ[A] t) i = algebraMap A T (b i) * t := by
  classical
  let _ := Fintype.ofFinite κ
  let E := (Algebra.TensorProduct.comm A (κ → A) T).trans
    (Algebra.TensorProduct.piScalarRight A A T κ)
  refine ⟨E.toRingEquiv, fun b t i ↦ ?_⟩
  change E (b ⊗ₜ[A] t) i = _
  simp [E, Algebra.smul_def]

/-- An arbitrary endomorphism acting coordinatewise forms a pushout square
over the diagonal. -/
theorem isFrobeniusPushout_pi (φ : A →+* A) (ψ : (κ → A) →+* (κ → A))
    (h : ∀ x i, ψ x i = φ (x i)) : IsFrobeniusPushout φ ψ := by
  obtain ⟨e, he⟩ := @exists_pi_equiv κ _ A A _ _ φ.toAlgebra
  refine ⟨e, fun b t ↦ funext fun i ↦ ?_⟩
  rw [he, Pi.mul_apply, h]
  rfl

variable (p : ℕ) [Fact p.Prime] [DeltaRing p A]

/-- In particular this applies to the actual Frobenius lift of the product. -/
theorem isFrobeniusPushout_delta_pi :
    IsFrobeniusPushout (DeltaRing.frobenius p A) (DeltaRing.frobenius p (κ → A)) :=
  isFrobeniusPushout_pi κ _ _ fun x i ↦ pi_frobenius_apply x i

/-- The Nygaard filtration on a finite split extension is extended
from the original ring. -/
theorem map_fil_delta_pi (I : Ideal A) (n : ℕ) :
    (fil (DeltaRing.frobenius p A) I n).map (algebraMap A (κ → A)) =
      fil (DeltaRing.frobenius p (κ → A)) (I.map (algebraMap A (κ → A))) n :=
  map_fil_of_flat (isFrobeniusPushout_delta_pi κ p) I n

/-- Graded base change for the coordinatewise Frobenius lift. -/
def grBaseChangePi (I : Ideal A) (n : ℕ) :
    (κ → A) ⊗[A] gr (DeltaRing.frobenius p A) I n ≃ₗ[κ → A]
      gr (DeltaRing.frobenius p (κ → A)) (I.map (algebraMap A (κ → A))) n :=
  grBaseChange (isFrobeniusPushout_delta_pi κ p) I n

end TauCeti.Prismatic.Nygaard
