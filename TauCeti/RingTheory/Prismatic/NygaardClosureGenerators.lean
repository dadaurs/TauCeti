/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightedKernel

-- Unfold the mod-parameter kernel condition.
import all TauCeti.RingTheory.Prismatic.NygaardClosedRecognition

/-!
# Propagation of residue generators through closure

In the transverse case the kernel bound also holds on actual Nygaard
ideals. Consequently residue generators on the dense ideals suffice on
the closed ideals. This permits iteration of the tensor calculation.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prismatic.Nygaard

variable {D : Type*} [CommRing D] {θ : D →+* D} {r d : D} (hd : IsRegular d)
  (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (M : ℕ → Ideal D) (hM : ∀ i, M i ≤ fil θ (span {d}) i)
  (hK : ModKernel θ r hd M hM) (ha : Antitone M)
  (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ)
  (hD : IsDerivedComplete (span {r}) D) (hzero : M 0 = ⊤)

local notation "I" => (span (singleton r) ⊔ span (singleton d))
local notation "N" => fil θ (span (singleton d))
local notation "F" => dividedFrobenius θ hd

include hr ht hK ha hθ hD hzero in
/-- The dense kernel calculation implies the same calculation for the
actual Nygaard filtration. -/
theorem ModKernel.actual : ModKernel θ r hd (N) (fun _ ↦ le_rfl) := by
  intro i x hx
  change F i x ∈ I at hx
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w, rfl⟩ := mem_span_singleton.mp hu
  have hw : Ideal.Quotient.mk (span {d}) (r * w) ∈ Set.range (grDividedFrobenius θ hd i) := by
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    rw [grDividedFrobenius_mk, ← he]
    change Ideal.Quotient.mk (span {d}) (r * w + v) = _
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero]
  obtain ⟨y, hy⟩ := ModKernel.saturated hd hr ht M hM hK ha hθ hD hzero i w hw
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    rw [grDividedFrobenius_mk] at hy
    change Ideal.Quotient.mk (span {d}) (F i y) = _ at hy
    refine ⟨(x - r • y).val, (dividedFrobenius_mem_span_singleton_iff hd _).mp ?_,
      y.val, y.property, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_smulₛₗ, hr, smul_eq_mul,
        ← he, map_sub, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero,
        map_mul, map_mul, hy, sub_self]
    · change x.val = x.val - r * y.val + r * y.val
      rw [sub_add_cancel]

include hr ht hK ha hθ hD hzero in
theorem ModKernel.dense_mod_stepError_pow (i n : ℕ) :
    N i ≤ M i ⊔ stepError (N) (r ^ n) i := by
  intro x hx
  let z : N i := ⟨x, hx⟩
  have hw : Ideal.Quotient.mk (span {d}) (F i z) ∈ Set.range (grDividedFrobenius θ hd i) :=
    ⟨Submodule.Quotient.mk z, grDividedFrobenius_mk θ hd z⟩
  obtain ⟨y, hy, he⟩ := (ModKernel.mem_range_iff hd hr ht M hM hK ha hθ hD hzero i
    (F i z)).mp hw n
  rw [← map_sub] at he
  have hk := ModKernel.actual hd hr ht M hM hK ha hθ hD hzero
  have hz : (y - z).val ∈ stepError (N) (r ^ n) i := (mem_stepError_iff _ _).mpr
    (ModKernel.lift hd hr ht _ _ hk i n (y - z) he)
  refine Submodule.mem_sup.mpr ⟨y.val, hy, _, (stepError (N) (r ^ n) i).neg_mem hz, ?_⟩
  change y.val + -(y.val - x) = x
  abel

theorem stepError_mono {M L : ℕ → Ideal D} (h : ∀ i, M i ≤ L i) (i : ℕ) :
    stepError M r i ≤ stepError L r i := by
  intro x hx
  obtain ⟨y, hy, z, hz, he⟩ := (mem_stepError_iff _ _).mp hx
  exact (mem_stepError_iff _ _).mpr ⟨y, h _ hy, z, h _ hz, he⟩

variable {R ι : Type*} [CommRing R] [Algebra R D]

include hr ht hK ha hθ hD hzero in
theorem ModKernel.spansStep (i : ℕ) (u : ι → D)
    (hspan : (M i).restrictScalars R ≤ Submodule.span R (Set.range u) ⊔
      (stepError M r i).restrictScalars R) :
    SpansStep R (filtration θ (span {d})) r i u := by
  rw [SpansStep, filtration_ideal]
  intro x hx
  have hdense := ModKernel.dense_mod_stepError_pow hd hr ht M hM hK ha hθ hD hzero i 1 hx
  rw [pow_one] at hdense
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hdense
  obtain ⟨a, ha', b, hb, rfl⟩ := Submodule.mem_sup.mp (hspan hy)
  exact Submodule.mem_sup.mpr ⟨a, ha', b + z, (stepError (N) r i).add_mem
    (stepError_mono hM i hb) hz, (add_assoc _ _ _).symm⟩

include hr ht hK in
/-- An element of a dense ideal which vanishes on the closed grade
modulo a power already vanishes on the dense grade modulo that power. -/
theorem ModKernel.reflect_stepError_pow (i n : ℕ) (x : M i)
    (hx : x.val ∈ stepError (N) (r ^ n) i) :
    x.val ∈ stepError M (r ^ n) i := by
  obtain ⟨y, hy, z, hz, he⟩ := (mem_stepError_iff _ _).mp hx
  let u : N i := ⟨y, fil_antitone i.le_succ hy⟩
  let v : N i := ⟨z, hz⟩
  have h : (⟨x.val, hM _ x.property⟩ : N i) = u + r ^ n • v := Subtype.ext he
  apply (mem_stepError_iff _ _).mpr
  apply ModKernel.lift hd hr ht M hM hK i n x
  rw [h, map_add, map_smulₛₗ, map_pow, hr, smul_eq_mul, span_singleton_pow]
  exact Submodule.mem_sup.mpr
    ⟨_, mem_span_singleton.mpr (dvd_mul_right _ _), _,
      (dividedFrobenius_mem_span_singleton_iff hd u).mpr hy, add_comm _ _⟩

/-- Degree `i` modulo the next step and the `n`th power of the parameter. -/
abbrev finiteGrade (r : D) (i n : ℕ) :=
  M i ⧸ Submodule.comap (M i).subtype (stepError M (r ^ n) i)

/-- Inclusion of the dense family on finite grades. -/
@[expose] def finiteGradeMap (r : D) (i n : ℕ) :
    finiteGrade M r i n →ₗ[D] finiteGrade (N) r i n :=
  Submodule.mapQ _ _ (Submodule.inclusion (hM i)) (fun _ hx ↦ stepError_mono hM i hx)

include hr ht hK ha hθ hD hzero in
theorem ModKernel.bijective_finiteGradeMap (i n : ℕ) :
    Function.Bijective (finiteGradeMap M hM r i n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [finiteGradeMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.Quotient.mk_eq_zero]
      exact ModKernel.reflect_stepError_pow hd hr ht M hM hK i n x
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp
        (ModKernel.dense_mod_stepError_pow hd hr ht M hM hK ha hθ hD hzero i n x.property)
      refine ⟨Submodule.Quotient.mk (⟨y, hy⟩ : M i), ?_⟩
      rw [finiteGradeMap, Submodule.mapQ_apply, Submodule.Quotient.eq]
      change y - x.val ∈ stepError (N) (r ^ n) i
      rw [← he, sub_add_cancel_left]
      exact (stepError (N) (r ^ n) i).neg_mem hz

/-- Reduction of a finite grade to a smaller precision. -/
@[expose] def finiteGradeReduce (r : D) (i : ℕ) {m n : ℕ} (h : m ≤ n) :
    finiteGrade M r i n →ₗ[D] finiteGrade M r i m := by
  refine Submodule.mapQ _ _ LinearMap.id ?_
  intro x hx
  change x.val ∈ stepError M (r ^ n) i at hx
  obtain ⟨a, ha', b, hb, he⟩ := (mem_stepError_iff _ _).mp hx
  obtain ⟨t, ht'⟩ := pow_dvd_pow r h
  rw [ht', mul_assoc] at he
  exact (mem_stepError_iff _ _).mpr ⟨a, ha', _, (M i).mul_mem_left t hb, he⟩

theorem finiteGradeMap_reduce (r : D) (i : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : finiteGrade M r i n) :
    finiteGradeReduce (N) r i h (finiteGradeMap M hM r i n x) =
      finiteGradeMap M hM r i m (finiteGradeReduce M r i h x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

end TauCeti.Prismatic.Nygaard
