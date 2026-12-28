/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFlatGrades
public import TauCeti.RingTheory.Prismatic.NygaardStepResidue
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Filtered presentations before completion

The union of a conjugate filtration need only give the ambient
module after completion. A bijection on completions detects the
kernel and surjectivity of reduction modulo the parameter. If the
target has no torsion, these facts also give saturation of the
images of the integral steps.
-/

public noncomputable section

open Ideal AdicCompletion
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {K U V : Type*} [CommRing K] [AddCommGroup U] [AddCommGroup V]
  [Module K U] [Module K V] {t : K} {f : U →ₗ[K] V}

local notation "I" => span (singleton t)

variable (hc : Function.Bijective (AdicCompletion.map (span {t}) f))

include hc in
theorem reflects_of_completion (x : U) (y : V) (he : f x = t • y) :
    ∃ z, t • z = x := by
  obtain ⟨w, hw⟩ := hc.surjective (of (I) V y)
  have h : of (I) U x = t • w := by
    apply hc.injective
    rw [map_of, he, map_smul, ← hw]
    exact (map_smul ((AdicCompletion.map (I) f).restrictScalars K) t w).symm
  have hm : of (I) U x ∈ ((I) ^ 1 • ⊤ : Submodule K (AdicCompletion (I) U)) := by
    rw [h, pow_one, Submodule.ideal_span_singleton_smul]
    exact ⟨w, Submodule.mem_top, rfl⟩
  have h0 := pow_smul_top_le_ker_eval (I) 1 hm
  rw [LinearMap.mem_ker, eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    pow_one, Submodule.ideal_span_singleton_smul] at h0
  obtain ⟨z, _, hz⟩ := h0
  exact ⟨z, hz⟩

include hc in
theorem dense_of_completion (y : V) : ∃ x z, t • z = f x - y := by
  obtain ⟨w, hw⟩ := hc.surjective (of (I) V y)
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (w.val 1)
  have he := congrArg (fun a ↦ a.val 1) hw
  rw [map_val_apply, ← hx] at he
  change Submodule.Quotient.mk (p := ((I) ^ 1 • ⊤ : Submodule K V)) (f x) =
    Submodule.Quotient.mk y at he
  rw [Submodule.Quotient.eq, pow_one, Submodule.ideal_span_singleton_smul] at he
  obtain ⟨z, _, hz⟩ := he
  exact ⟨x, z, hz⟩

include hc in
theorem saturated_image_of_completion (ht : IsLeftRegular t) (hv : IsSMulRegular V t)
    (M : Submodule K U) (hm : Module.Flat K (U ⧸ M)) (y : V) (hy : t • y ∈ M.map f) :
    y ∈ M.map f := by
  obtain ⟨x, hx, he⟩ := hy
  obtain ⟨z, hz⟩ := reflects_of_completion hc x y he
  subst x
  exact ⟨z, saturated_of_flat_quotient M ht hm z hx, hv ((map_smul f t z).symm.trans he)⟩

/-- A presentation of a completed module by an increasing filtration
whose integral grades are flat. The map need not be surjective. -/
structure FlatExhaustion (t : K) (U V : Type*) [AddCommGroup U] [AddCommGroup V]
    [Module K U] [Module K V] where
  map : U →ₗ[K] V
  complete : Function.Bijective (AdicCompletion.map (span {t}) map)
  step : ℕ → Submodule K U
  mono : Monotone step
  exhaustive : ∀ x, ∃ n, x ∈ step n
  zero : Module.Flat K (step 0)
  grade : ∀ n, Module.Flat K ((step (n + 1)) ⧸ (step n).comap (step (n + 1)).subtype)

namespace FlatExhaustion

variable (b : FlatExhaustion t U V)

theorem flat :
    Module.Flat K U ∧ (∀ n, Module.Flat K (b.step n)) ∧ ∀ n, Module.Flat K (U ⧸ b.step n) :=
  flat_steps_of_flat_grades b.step b.mono b.exhaustive b.zero b.grade

theorem saturated (ht : IsLeftRegular t) (hv : IsSMulRegular V t) (n : ℕ) :
    IsSMulRegular (V ⧸ (b.step n).map b.map) t :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    (saturated_image_of_completion b.complete ht hv _ (b.flat.2.2 n))

variable {L D : Type*} [CommRing L] [AddCommGroup D] [Module L D]
  (σ : K →+* L) (hσ : Function.Surjective σ) (q : V →+ D)
  (hl : ∀ a x, q (a • x) = σ a • q x) (ht : IsLeftRegular t)
  (hz : σ t = 0) (hq : Function.Surjective q) (hk : ∀ x, q x = 0 → ∃ y, t • y = x)

include b hl hz hq in
theorem surjective_reduction : Function.Surjective (q.comp b.map.toAddMonoidHom) := by
  intro y
  obtain ⟨z, rfl⟩ := hq y
  obtain ⟨x, w, hw⟩ := dense_of_completion b.complete z
  refine ⟨x, sub_eq_zero.mp ?_⟩
  change q (b.map x) - q z = 0
  rw [← map_sub, ← hw, hl, hz, zero_smul]

include b ht hz hq hk in
theorem flat_reduction :
    Module.Flat L D ∧ (∀ n, Module.Flat L (reducedStep σ hσ q hl ((b.step n).map b.map))) ∧
      ∀ n, Module.Flat L (D ⧸ reducedStep σ hσ q hl ((b.step n).map b.map)) := by
  let F := q.comp b.map.toAddMonoidHom
  have hF (a : K) (x : U) : F (a • x) = σ a • F x := by
    change q (b.map (a • x)) = _
    rw [map_smul, hl]
    rfl
  have hs := b.surjective_reduction σ q hl hz hq
  have hr (x : U) (hx : F x = 0) : ∃ y, t • y = x := by
    obtain ⟨y, hy⟩ := hk _ hx
    exact reflects_of_completion b.complete x y hy.symm
  have he (n : ℕ) : reducedStep σ hσ q hl ((b.step n).map b.map) =
      reducedStep σ hσ F hF (b.step n) := by
    ext y
    rw [mem_reducedStep, mem_reducedStep]
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨flat_of_residue_quotient σ F hs hF hσ
    (fun x hx ↦ ⟨t, hz, hr x hx⟩) b.flat.1, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [he]
    exact flat_reducedStep σ hσ F hF _ ht hz hr (b.flat.2.1 n) (b.flat.2.2 n)
  · rw [he]
    exact flat_quotient_reducedStep σ hσ F hF _ hz hs hr (b.flat.2.2 n)

end FlatExhaustion

end TauCeti.Prismatic.Nygaard
