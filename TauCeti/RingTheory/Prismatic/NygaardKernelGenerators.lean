/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDenseSaturation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

-- Unfold the dense kernel condition.
import all TauCeti.RingTheory.Prismatic.NygaardClosedRecognition

/-!
# Testing the dense kernel condition on generators

The mod-parameter kernel calculation for a closed convolution reduces
to linear independence in the residue module. Generators need only span
modulo the next step and the parameter times the current step. The
coefficient homomorphism accounts for the Frobenius scalar twist.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {D : Type*} [CommRing D] {θ : D →+* D} {r d : D} (hd : IsRegular d)
  (hr : θ r = r) (M : ℕ → Ideal D) (hM : ∀ i, M i ≤ fil θ (span {d}) i)

local notation "I" => (span (singleton r) ⊔ span (singleton d))

/-- The error ideal at one filtration step. -/
def stepError (r : D) (i : ℕ) : Ideal D := M (i + 1) ⊔ r • M i

theorem mem_stepError_iff {x : D} (i : ℕ) :
    x ∈ stepError M r i ↔ ∃ y ∈ M (i + 1), ∃ z ∈ M i, x = y + r * z := by
  rw [stepError, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, _, ⟨z, hz, rfl⟩, h⟩
    exact ⟨y, hy, z, hz, h.symm⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, r * z, ⟨z, hz, rfl⟩, rfl⟩

/-- Divided Frobenius on the dense ideal, reduced modulo both parameters. -/
def residueDivided (r : D) (i : ℕ) : M i →+ D ⧸ (span {r} ⊔ span {d}) :=
  (Ideal.Quotient.mk (span {r} ⊔ span {d})).toAddMonoidHom.comp
    ((dividedFrobenius θ hd i).toAddMonoidHom.comp
      (Submodule.inclusion (hM i)).toAddMonoidHom)

theorem residueDivided_apply (i : ℕ) (x : M i) :
    residueDivided hd M hM r i x =
      Ideal.Quotient.mk I (dividedFrobenius θ hd i ⟨x.val, hM i x.property⟩) := by rfl

theorem residueDivided_smul (i : ℕ) (x : M i) (b : D) :
    residueDivided hd M hM r i (b • x) =
      Ideal.Quotient.mk I (θ b) * residueDivided hd M hM r i x := by
  let y : fil θ (span {d}) i := ⟨x.val, hM i x.property⟩
  rw [residueDivided_apply, residueDivided_apply]
  change Ideal.Quotient.mk I (dividedFrobenius θ hd i (b • y)) = _
  rw [map_smulₛₗ, smul_eq_mul, map_mul]

include hr in
theorem residueDivided_stepError (i : ℕ) (x : M i) (hx : x.val ∈ stepError M r i) :
    residueDivided hd M hM r i x = 0 := by
  obtain ⟨y, hy, z, hz, he⟩ := (mem_stepError_iff M i).mp hx
  have hy' : y ∈ M i := by
    have h := (M i).sub_mem x.property ((M i).mul_mem_left r hz)
    rwa [he, add_sub_cancel_right] at h
  have he' : x = (⟨y, hy'⟩ : M i) + r • (⟨z, hz⟩ : M i) := Subtype.ext he
  rw [he', map_add, residueDivided_smul, hr,
    Ideal.Quotient.eq_zero_iff_mem.mpr (show r ∈ I from
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))), zero_mul, add_zero,
    residueDivided_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_right ((dividedFrobenius_mem_span_singleton_iff hd _).mpr (hM _ hy))

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R D]
  [Algebra K (D ⧸ (span {r} ⊔ span {d}))]
  (σ : R →+* K)
  (hσ : ∀ a : R, algebraMap K (D ⧸ (span {r} ⊔ span {d})) (σ a) =
    Ideal.Quotient.mk (span {r} ⊔ span {d}) (θ (algebraMap R D a)))
  (hker : ∀ i (a : R), σ a = 0 → ∀ x ∈ M i, a • x ∈ stepError M r i)

include hσ in
theorem residueDivided_algebra_smul (i : ℕ) (x : M i) (a : R) :
    residueDivided hd M hM r i (algebraMap R D a • x) =
      σ a • residueDivided hd M hM r i x := by
  rw [residueDivided_smul, Algebra.smul_def, hσ]

include hr hσ hker in
/-- A spanning family of residue-independent divided values suffices
for the dense kernel condition. The indexing sets may be infinite. -/
theorem modKernel_of_linearIndependent {ι : ℕ → Type*} (v : ∀ i, ι i → M i)
    (hspan : ∀ i, (M i).restrictScalars R ≤
      Submodule.span R (Set.range (fun j ↦ (v i j).val)) ⊔
        (stepError M r i).restrictScalars R)
    (hind : ∀ i, LinearIndependent K (fun j ↦ residueDivided hd M hM r i (v i j))) :
    ModKernel θ r hd M hM := by
  intro i x hx
  have hx' : residueDivided hd M hM r i x = 0 := by
    rw [residueDivided_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (hspan i x.property)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  let t : M i := ∑ j ∈ c.support, algebraMap R D (c j) • v i j
  have ht : (t : D) = y := by
    unfold t
    rw [Submodule.coe_sum]
    simpa only [Finsupp.sum, Submodule.coe_smul_of_tower, Algebra.smul_def,
      smul_eq_mul, Algebra.algebraMap_self_apply] using hc
  have hz' : (x - t).val ∈ stepError M r i := by
    change x.val - t.val ∈ _
    rw [ht, ← he, add_sub_cancel_left]
    exact hz
  have ht' := residueDivided_stepError hd hr M hM i _ hz'
  rw [map_sub, hx', zero_sub, neg_eq_zero] at ht'
  unfold t at ht'
  rw [map_sum] at ht'
  simp_rw [residueDivided_algebra_smul hd M hM σ hσ] at ht'
  have hc' := linearIndependent_iff'.mp (hind i) c.support (fun j ↦ σ (c j)) ht'
  apply (mem_stepError_iff M i).mp
  rw [← he, ← hc, Finsupp.sum]
  exact (stepError M r i).add_mem ((stepError M r i).sum_mem
    (fun j hj ↦ hker i _ (hc' j hj) _ (v i j).property)) hz

omit [Algebra K (D ⧸ (span {r} ⊔ span {d}))] in
/-- A coefficient in the kernel contributes either a parameter multiple
or an element of the next step. -/
theorem smul_mem_stepError_of_ker {s e : R} (hs : algebraMap R D s = r)
    (he : ∀ n, ∀ x ∈ M n, e • x ∈ M (n + 1))
    (hk : RingHom.ker σ ≤ span {s} ⊔ span {e}) (n : ℕ) (a : R) (ha : σ a = 0)
    (x : D) (hx : x ∈ M n) : a • x ∈ stepError M r n := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp (hk (RingHom.mem_ker.mpr ha))
  obtain ⟨y, rfl⟩ := mem_span_singleton.mp hb
  obtain ⟨z, rfl⟩ := mem_span_singleton.mp hc
  have hmem (u : R) : u • x ∈ M n := by
    rw [Algebra.smul_def]
    exact (M n).mul_mem_left _ hx
  rw [add_smul, mul_smul, mul_smul, Algebra.smul_def s, hs]
  exact (mem_stepError_iff M n).mpr
    ⟨_, he n _ (hmem z), _, hmem y, add_comm _ _⟩

end TauCeti.Prismatic.Nygaard
