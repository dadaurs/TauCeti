/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightLift

/-!
# Generating every Nygaard step from the ambient residue module

Suppose the generators span modulo the two coefficients `s,e`, where
Frobenius fixes the image of `s` and sends the image of `e` to `d`.
Independence of their divided values and transversality imply generation
in every degree. No freeness or generation of filtration steps is assumed.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {D R ι : Type*} [CommRing D] [CommRing R] [Algebra R D]
  {θ : D →+* D} {r d : D} {e s : R} (hd : IsRegular d)
  (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (he : θ (algebraMap R D e) = d) (hs : algebraMap R D s = r)
  (w : ι → ℕ) (u U : ι → D) (hU : ∀ a, d ^ w a * U a = θ (u a))

local notation "N" => fil θ (span (singleton d))
local notation "P" i:max => Submodule.restrictScalars R (N i)
local notation "W" n:max => Submodule.span R (Set.range (weightLift e w u n))
local notation "L" n:max => Submodule.span R (Set.range (weighted e w u n))
local notation "H" n:max => Submodule.span R (Set.range (fun a : {a // n < w a} ↦ u a))

include he hU in
theorem raise_mem_next_span (n : ℕ) (h : P n ≤ W n ⊔ (e • P n ⊔ s • P n)) :
    e • P n ≤ W (n + 1) ⊔ (e • P (n + 1) ⊔ s • P (n + 1)) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hx)
  obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hb
  change e • (a + (e • y + s • z)) ∈ _
  rw [smul_add, smul_add, smul_comm e s]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (Submodule.mem_sup.mpr
    ⟨_, ⟨_, raise_mem he n y hy, rfl⟩, _, ⟨_, raise_mem he n z hz, rfl⟩, rfl⟩))
  exact (sup_le_sup_left (show e • P (n + 1) ≤ e • P (n + 1) ⊔ s • P (n + 1)
    from le_sup_left) _) (raise_weightLift_le (e := e) w u U hU n ⟨a, ha, rfl⟩)

variable {K : Type*} [CommRing K] [Algebra K (D ⧸ (span {r} ⊔ span {d}))]
  (σ : R →+* K)
  (hσ : ∀ a : R, algebraMap K (D ⧸ (span {r} ⊔ span {d})) (σ a) =
    Ideal.Quotient.mk (span {r} ⊔ span {d}) (θ (algebraMap R D a)))
  (hk : RingHom.ker σ ≤ span {s} ⊔ span {e})
  (hind : LinearIndependent K (fun a ↦ Ideal.Quotient.mk (span {r} ⊔ span {d}) (U a)))

include hd hr he hs hU hσ hk hind in
theorem weightLift_cancel (n : ℕ) (h : P n ≤ W n ⊔ (e • P n ⊔ s • P n)) :
    P (n + 1) ≤ H n ⊔ (e • P n ⊔ s • P n) := by
  intro x hx
  obtain ⟨a, ha, b, hb, heq⟩ := Submodule.mem_sup.mp (h (fil_antitone n.le_succ hx))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (weightLift_split (e := e) w u n ha)
  have hzn := (high_weight_le (e := e) w u U hU n hz).2
  have herror : y ∈ stepError (N) r n := by
    have hb' : b ∈ stepError (N) r n := by
      obtain ⟨_, ⟨a, ha', rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hb
      change e • a + s • c ∈ _
      exact (mem_stepError_iff _ _).mpr ⟨_, raise_mem he n _ ha', c, hc,
        by rw [Algebra.smul_def s, hs]⟩
    have hle : N (n + 1) ≤ stepError (N) r n := fun v hv ↦
      (mem_stepError_iff _ _).mpr ⟨v, hv, 0, Ideal.zero_mem _, by simp⟩
    have hy' := (stepError (N) r n).sub_mem
      ((stepError (N) r n).sub_mem (hle hx) hb') (hle hzn)
    rwa [← heq, add_sub_cancel_right, add_sub_cancel_right] at hy'
  have hy' := low_weight_cancel hd hr he w u U hU σ hσ hk hind n y hy herror
  exact Submodule.mem_sup.mpr ⟨z, hz, y + b, Submodule.add_mem _ hy' hb,
    by rw [← heq, ← add_assoc, add_comm z]⟩

variable (hgen : (⊤ : Submodule R D) ≤ Submodule.span R (Set.range u) ⊔
  (e • (⊤ : Submodule R D) ⊔ s • (⊤ : Submodule R D)))

include hd hr ht he hs hU hσ hk hind hgen in
/-- Generation modulo both coefficients at every degree, with all weights. -/
theorem weightLift_generate (n : ℕ) :
    P n ≤ W n ⊔ (e • P n ⊔ s • P n) := by
  induction n with
  | zero =>
    have h : weightLift e w u 0 = u := by ext; simp [weightLift]
    simpa [h] using hgen
  | succ n ih =>
    intro x hx
    obtain ⟨z, hz, b, hb, heq⟩ := Submodule.mem_sup.mp
      (weightLift_cancel hd hr he hs w u U hU σ hσ hk hind n ih hx)
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hb
    change z + (e • a + s • c) = x at heq
    obtain ⟨hz', hzn⟩ := high_weight_le (e := e) w u U hU n hz
    have hc' : c ∈ N (n + 1) := by
      apply cancel_parameter_step hd hr ht hs n c hc
      have h := (N (n + 1)).sub_mem hx ((N (n + 1)).add_mem hzn (raise_mem he n a ha))
      rwa [← heq, ← add_assoc, add_sub_cancel_left] at h
    rw [← heq]
    refine Submodule.add_mem _ (Submodule.mem_sup_left hz') (Submodule.add_mem _
      (raise_mem_next_span he w u U hU n ih ⟨a, ha, rfl⟩) ?_)
    exact Submodule.mem_sup_right (Submodule.mem_sup_right ⟨c, hc', rfl⟩)

include hd hr ht he hs hU hσ hk hind hgen in
/-- The low weights alone generate the residue grade. -/
theorem spansStep_of_weightLift (n : ℕ) :
    SpansStep R (filtration θ (span {d})) r n (weighted e w u n) := by
  rw [SpansStep, filtration_ideal]
  intro x hx
  obtain ⟨a, ha, b, hb, heq⟩ := Submodule.mem_sup.mp
    (weightLift_generate hd hr ht he hs w u U hU σ hσ hk hind hgen n hx)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (weightLift_split (e := e) w u n ha)
  obtain ⟨_, ⟨t, ht', rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hb
  change y + z + (e • t + s • c) = x at heq
  refine Submodule.mem_sup.mpr ⟨y, hy, z + (e • t + s • c), ?_, by rwa [← add_assoc]⟩
  apply (mem_stepError_iff _ _).mpr
  refine ⟨_, (N (n + 1)).add_mem (high_weight_le (e := e) w u U hU n hz).2
    (raise_mem he n t ht'), c, hc, ?_⟩
  rw [Algebra.smul_def s, hs, add_assoc]

include hd hr ht he hs hU hσ hk hind hgen in
theorem modKernel_of_weightLift :
    ModKernel θ r hd (N) (fun _ ↦ le_rfl) := by
  refine modKernel_of_weighted hd he (N) (fun _ ↦ le_rfl) w u U hU σ hσ hk hs hr
    (raise_mem he) (weighted_fil_mem he w u U hU) ?_ hind
  intro n
  have h := spansStep_of_weightLift hd hr ht he hs w u U hU σ hσ hk hind hgen n
  rwa [SpansStep, filtration_ideal] at h

include hd hr ht he hs hU hσ hk hind hgen in
/-- Ambient generation and independence determine the actual divided
image, assuming continuity and derived completeness. -/
theorem range_of_weightLift (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ)
    (hD : IsDerivedComplete (span {r}) D) (i : ℕ) :
    (gradeToTwist θ hd i).hom.range =
      ⨅ n : ℕ, weightSpan θ d w U i ⊔ r ^ n • (⊤ : Submodule D (twist θ (D ⧸ span {d}))) :=
  ModKernel.range_eq_closed_weightSpan hd he w u U hU hr ht (N) (fun _ ↦ le_rfl)
    (modKernel_of_weightLift hd hr ht he hs w u U hU σ hσ hk hind hgen)
    fil_antitone hθ hD fil_zero i
    (spansStep_of_weightLift hd hr ht he hs w u U hU σ hσ hk hind hgen i)

end TauCeti.Prismatic.Nygaard
