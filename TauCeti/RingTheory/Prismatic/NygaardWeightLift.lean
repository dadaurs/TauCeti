/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightedImage

/-!
# Raising generators through the Nygaard filtration

Multiplication by the coefficient `e` with Frobenius `d` raises the
Nygaard degree. At level `n`, a generator of weight `w` is multiplied
by `e ^ (n - w)` using truncated subtraction. Generators of weight
strictly greater than `n` already vanish on the grade.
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

/-- All generators, raised to at least the specified weight. -/
@[expose] def weightLift (e : R) (w : ι → ℕ) (u : ι → D) (n : ℕ) (a : ι) : D :=
  e ^ (n - w a) • u a

include hU in
theorem high_weight_mem {n : ℕ} {a : ι} (h : n ≤ w a) : u a ∈ N n :=
  fil_antitone h (mem_fil_span_singleton_iff.mpr ⟨_, (hU a).symm⟩)

include he hU in
theorem weightLift_mem (n : ℕ) (a : ι) : weightLift e w u n a ∈ N n := by
  rcases le_total (w a) n with h | h
  · exact weighted_fil_mem he w u U hU n ⟨a, h⟩
  · rw [weightLift, Nat.sub_eq_zero_of_le h, pow_zero, one_smul]
    exact high_weight_mem w u U hU h

include he in
theorem raise_mem (n : ℕ) (x : D) (hx : x ∈ N n) : e • x ∈ N (n + 1) := by
  rw [Algebra.smul_def, mul_comm]
  exact mul_mem_fil hx (mem_fil_span_singleton_iff.mpr (by rw [he, pow_one]))

include hd hr ht hs in
theorem cancel_parameter_step (n : ℕ) (x : D) (hx : x ∈ N n)
    (h : s • x ∈ N (n + 1)) : x ∈ N (n + 1) := by
  let y : N n := ⟨x, hx⟩
  rw [Algebra.smul_def, hs] at h
  have h' := (dividedFrobenius_mem_span_singleton_iff hd (r • y)).mpr h
  rw [map_smulₛₗ, hr, smul_eq_mul, mem_span_singleton] at h'
  exact (dividedFrobenius_mem_span_singleton_iff hd y).mp
    (mem_span_singleton.mpr (ht _ h'))

local notation "W" n:max => Submodule.span R (Set.range (weightLift e w u n))
local notation "L" n:max => Submodule.span R (Set.range (weighted e w u n))

theorem weightLift_split (n : ℕ) :
    W n ≤ L n ⊔ Submodule.span R (Set.range (fun a : {a // n < w a} ↦ u a)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt (w a) n with h | h
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨a, h⟩, rfl⟩)
  · rw [weightLift, Nat.sub_eq_zero_of_le h.le, pow_zero, one_smul]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨a, h⟩, rfl⟩)

include hU in
theorem high_weight_le (n : ℕ) :
    Submodule.span R (Set.range (fun a : {a // n < w a} ↦ u a)) ≤
      W (n + 1) ⊓ P (n + 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  refine ⟨Submodule.subset_span ⟨a.val, ?_⟩, high_weight_mem w u U hU a.property⟩
  rw [weightLift, Nat.sub_eq_zero_of_le a.property, pow_zero, one_smul]

include hU in
theorem raise_weightLift_le (n : ℕ) :
    e • W n ≤ W (n + 1) ⊔ e • P (n + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  change e • x ∈ _
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rcases le_or_gt (w a) n with h | h
    · apply Submodule.mem_sup_left
      refine Submodule.subset_span ⟨a, ?_⟩
      rw [weightLift, weightLift, Nat.succ_sub h, pow_succ', mul_smul]
    · rw [weightLift, Nat.sub_eq_zero_of_le h.le, pow_zero, one_smul]
      exact Submodule.mem_sup_right ⟨u a, high_weight_mem w u U hU h, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

include he hU in
theorem low_weight_le (n : ℕ) : L n ≤ P n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact weighted_fil_mem he w u U hU n a

variable {K : Type*} [CommRing K] [Algebra K (D ⧸ (span {r} ⊔ span {d}))]
  (σ : R →+* K)
  (hσ : ∀ a : R, algebraMap K (D ⧸ (span {r} ⊔ span {d})) (σ a) =
    Ideal.Quotient.mk (span {r} ⊔ span {d}) (θ (algebraMap R D a)))
  (hk : RingHom.ker σ ≤ span {s} ⊔ span {e})

omit [Algebra K (D ⧸ (span {r} ⊔ span {d}))] in
include hk in
theorem smul_mem_pair_of_ker (Q : Submodule R D) (a : R) (ha : σ a = 0)
    (x : D) (hx : x ∈ Q) : a • x ∈ e • Q ⊔ s • Q := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp (hk (RingHom.mem_ker.mpr ha))
  obtain ⟨y, rfl⟩ := mem_span_singleton.mp hb
  obtain ⟨z, rfl⟩ := mem_span_singleton.mp hc
  rw [add_smul, mul_smul, mul_smul]
  exact Submodule.mem_sup.mpr ⟨_, ⟨_, Q.smul_mem z hx, rfl⟩,
    _, ⟨_, Q.smul_mem y hx, rfl⟩, add_comm _ _⟩

include hd he hr hU hk hσ in
/-- A linear combination of the low-weight generators which vanishes
on the residue grade has all coefficients in the parameter ideal. -/
theorem low_weight_cancel
    (hind : LinearIndependent K (fun a ↦ Ideal.Quotient.mk (span {r} ⊔ span {d}) (U a)))
    (n : ℕ) (x : D) (hx : x ∈ L n) (hz : x ∈ stepError (N) r n) :
    x ∈ e • P n ⊔ s • P n := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let v (a : {a // w a ≤ n}) : N n := ⟨_, weighted_fil_mem he w u U hU n a⟩
  let y : N n := ∑ a ∈ c.support, algebraMap R D (c a) • v a
  have hy : (y : D) = x := by
    unfold y
    rw [Submodule.coe_sum]
    simpa only [Finsupp.sum, v, Submodule.coe_smul_of_tower, Algebra.smul_def, smul_eq_mul,
      Algebra.algebraMap_self_apply] using hc
  have hy' := residueDivided_stepError hd hr (N) (fun _ ↦ le_rfl) n y (hy.symm ▸ hz)
  unfold y at hy'
  rw [map_sum] at hy'
  simp_rw [residueDivided_algebra_smul hd (N) (fun _ ↦ le_rfl) σ hσ] at hy'
  unfold v at hy'
  simp_rw [residueDivided_weighted hd he (N) (fun _ ↦ le_rfl) w u U hU] at hy'
  have hli := hind.comp (fun a : {a // w a ≤ n} ↦ a.val) Subtype.val_injective
  have hzero := linearIndependent_iff'.mp hli c.support (fun j ↦ σ (c j)) hy'
  rw [← hc, Finsupp.sum]
  exact Submodule.sum_mem _ fun j hj ↦
    smul_mem_pair_of_ker σ hk _ _ (hzero j hj) _ (weighted_fil_mem he w u U hU n j)

end TauCeti.Prismatic.Nygaard
