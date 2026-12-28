/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebra
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Reduction of completed monoid algebras

At finite adic precision the coefficients of a completed monoid algebra
have finite support. Reducing them gives the ordinary monoid algebra over
the quotient. For a finitely generated ideal the kernel is exactly the
corresponding ideal multiple of the completion.
-/

public noncomputable section

namespace AddMonoidAlgebra

open DirectSum Filter

variable {R M : Type*} [CommRing R] [AddMonoid M] (I : Ideal R) [IsAdicComplete I R]
  (n : ℕ)

local notation "Ω" => I.extendedIdealCompletion (AddMonoidAlgebra R M)
local notation "σ" => Ideal.Quotient.mk (I ^ n)

theorem finite_support_completedCoeff_mod (x : Ω) :
    (Function.support fun m ↦ (σ) (completedCoeff I m x)).Finite := by
  apply (eventually_cofinite.mp
    (adicCoord_decay I (fun _ : M ↦ R) (completedCoefficientEquiv I x) n)).subset
  intro m hm h
  apply hm
  rw [Ideal.Quotient.eq_zero_iff_mem, completedCoeff_apply]
  simpa using h

/-- Coefficient reduction of a completed monoid algebra at finite precision. -/
def completedReduction : Ω →ₛₗ[σ] AddMonoidAlgebra (R ⧸ I ^ n) M where
  toFun x := ofCoeff (Finsupp.ofSupportFinite _ (finite_support_completedCoeff_mod I n x))
  map_add' x y := by
    ext m
    change (σ) (completedCoeff I m (x + y)) =
      (σ) (completedCoeff I m x) + (σ) (completedCoeff I m y)
    rw [map_add, map_add]
  map_smul' r x := by
    ext m
    change (σ) (completedCoeff I m (r • x)) = (σ) r * (σ) (completedCoeff I m x)
    rw [map_smul, smul_eq_mul, map_mul]

theorem coeff_completedReduction (x : Ω) (m : M) :
    (completedReduction I n x).coeff m = (σ) (completedCoeff I m x) := (rfl)

theorem completedReduction_of (a : AddMonoidAlgebra R M) :
    completedReduction I n (I.extendedIdealToCompletionₐ _ a) =
      ofCoeff (a.coeff.mapRange (σ) (map_zero _)) := by
  ext m
  rw [coeff_completedReduction, completedCoeff_of]
  rfl

theorem surjective_completedReduction :
    Function.Surjective (completedReduction (M := M) I n) := by
  intro y
  obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective (σ) (map_zero _)
    (Ideal.Quotient.mk_surjective) y.coeff
  exact ⟨I.extendedIdealToCompletionₐ _ (ofCoeff x),
    (completedReduction_of I n _).trans (congrArg ofCoeff hx)⟩

theorem completedReduction_eq_zero_iff (hI : I.FG) (x : Ω) :
    completedReduction I n x = 0 ↔ x ∈ I ^ n • (⊤ : Submodule R Ω) := by
  have h : completedReduction I n x = 0 ↔
      AdicCompletion.eval I _ n (completedCoefficientEquiv I x) = 0 := by
    rw [eval_eq_zero_iff_adicCoord_mem]
    constructor
    · intro hx m
      have he := congrArg (fun y : AddMonoidAlgebra (R ⧸ I ^ n) M ↦ y.coeff m) hx
      simpa [coeff_completedReduction, Ideal.Quotient.eq_zero_iff_mem,
        completedCoeff_apply] using he
    · intro hx
      ext m
      rw [coeff_completedReduction, coeff_zero, _root_.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem,
        completedCoeff_apply]
      simpa using hx m
  rw [h, ← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hI]
  constructor
  · intro hx
    have he := Submodule.smul_top_le_comap_smul_top (I ^ n)
      (completedCoefficientEquiv I (M := M)).symm.toLinearMap hx
    simpa [Submodule.mem_comap] using he
  · intro hx
    exact Submodule.smul_top_le_comap_smul_top (I ^ n)
      (completedCoefficientEquiv I (M := M)).toLinearMap hx

end AddMonoidAlgebra
