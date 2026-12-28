/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Algebra.Regular.SMul

/-!
# Completing a linear map with bijective regular special fibre

For a single parameter, reflection of divisibility and regularity
in the target suffice for injectivity after completion. Surjectivity
is tested separately on the residue module.
-/

public noncomputable section

open Ideal AdicCompletion
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] {t : R} {f : M →ₗ[R] N}
  (ht : IsSMulRegular N t) (hr : ∀ x y, f x = t • y → ∃ z, x = t • z)

local notation "I" => span (singleton t)

include ht hr in
theorem reflects_pow_smul (n : ℕ) (x : M) (y : N) (h : f x = t ^ n • y) :
    ∃ z, x = t ^ n • z := by
  induction n generalizing x with
  | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    rw [pow_succ', mul_smul] at h
    obtain ⟨u, rfl⟩ := hr _ _ h
    rw [map_smul] at h
    obtain ⟨z, rfl⟩ := ih _ (ht h)
    exact ⟨z, by rw [pow_succ', mul_smul]⟩

include ht hr in
theorem injective_reduceModIdeal_pow (n : ℕ) :
    Function.Injective (f.reduceModIdeal ((I) ^ n)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
  change Submodule.Quotient.mk (p := ((I) ^ n • ⊤ : Submodule R N)) (f x) = 0 at ha
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, span_singleton_pow,
    Submodule.ideal_span_singleton_smul]
  rw [Submodule.Quotient.mk_eq_zero, span_singleton_pow,
    Submodule.ideal_span_singleton_smul] at ha
  obtain ⟨y, _, hy⟩ := ha
  obtain ⟨z, hz⟩ := reflects_pow_smul ht hr n x y hy.symm
  exact ⟨z, Submodule.mem_top, hz.symm⟩

include ht hr in
theorem injective_completion_map : Function.Injective (AdicCompletion.map (I) f) := by
  intro x y he
  ext n
  exact injective_reduceModIdeal_pow ht hr n (congrArg (fun z ↦ z.val n) he)

/-- Extend a residue presentation to a presentation of the complete module. -/
def regularCompletionEquiv [IsAdicComplete (I) N]
    (hs : Function.Surjective ((Submodule.mkQ ((I) • ⊤)).comp f)) :
    AdicCompletion (I) M ≃ₗ[R] N :=
  (LinearEquiv.ofBijective ((AdicCompletion.map (I) f).restrictScalars R)
    ⟨injective_completion_map ht hr, map_surjective_of_mkQ_comp_surjective hs⟩).trans
    (ofLinearEquiv (I) N).symm

theorem regularCompletionEquiv_of [IsAdicComplete (I) N]
    (hs : Function.Surjective ((Submodule.mkQ ((I) • ⊤)).comp f)) (x : M) :
    regularCompletionEquiv ht hr hs (of (I) M x) = f x := by
  change (ofLinearEquiv (I) N).symm (AdicCompletion.map (I) f (of (I) M x)) = _
  rw [map_of, ofLinearEquiv_symm_of]

end TauCeti.Prismatic.Nygaard
