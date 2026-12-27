/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.InvertedTwist
public import TauCeti.RingTheory.WittVector.IntegralEquation
import Mathlib.RingTheory.Localization.Integer

/-!
# Cyclotomic denominators of Frobenius systems

Over the Witt vectors of the fraction field, consider a Frobenius equation with a
matrix defined after inverting the shifted cyclotomic generator. Multiplying the
solution by a power of μ clears the Frobenius denominators, so the resulting vector
is integral. This applies in particular to both directions of a Frobenius comparison.
-/

public section

noncomputable section

open WittVector

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {S k Γ ι : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [PerfectRing k p] [LinearOrderedCommGroupWithZero Γ] [Fintype ι]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)

include hf hv in
/-- A common power of μ clears all the coordinates of a solution. -/
theorem exists_mu_pow_mul_mem_range_of_frobenius_eq
    (A : ι → ι → Localization.Away (xiTilde p ε)) (x : ι → WittVector p k)
    (h : ∀ i, WittVector.frobenius (x i) = ∑ j, xiTildeWittMap p f hε (A i j) * x j) :
    ∃ n : ℕ, ∀ i, WittVector.map f (mu p ε) ^ n * x i ∈ Set.range (WittVector.map f) := by
  obtain ⟨⟨d, n, rfl⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (xiTilde p ε)) (Function.uncurry A)
  have hA (i j : ι) : ∃ a : WittVector p S, WittVector.map f a =
      WittVector.map f (xiTilde p ε) ^ n * xiTildeWittMap p f hε (A i j) := by
    obtain ⟨a, ha⟩ := hd (i, j)
    refine ⟨a, ?_⟩
    rw [← xiTildeWittMap_comp p f hε, RingHom.comp_apply, ha, Algebra.smul_def, map_mul,
      RingHom.comp_apply, ← map_pow, ← map_pow]
    rfl
  choose B hB using hA
  let u := WittVector.map f (mu p ε)
  have hu : WittVector.frobenius u = WittVector.map f (xiTilde p ε) * u := by
    unfold u
    rw [← WittVector.map_frobenius, ← map_mul, ← frobeniusEquiv_mu_eq_xiTilde_mul]
    rfl
  refine ⟨n, WittVector.mem_range_map_of_frobenius_eq_sum_mul_add f v hv B hf
    (fun i ↦ u ^ n * x i) (fun _ ↦ 0) ?_⟩
  intro i
  rw [map_mul, map_pow, hu, mul_pow, h, Finset.mul_sum, map_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB]
  ac_rfl

include hf hv in
/-- In the common Witt extension the solution lies in the image of the localization at μ. -/
theorem mem_range_muWittMap_of_frobenius_eq
    (A : ι → ι → Localization.Away (xiTilde p ε)) (x : ι → WittVector p k)
    (h : ∀ i, WittVector.frobenius (x i) = ∑ j, xiTildeWittMap p f hε (A i j) * x j) (i : ι) :
    x i ∈ Set.range (muWittMap p f hε) := by
  obtain ⟨n, hn⟩ := exists_mu_pow_mul_mem_range_of_frobenius_eq f hf v hv hε A x h
  obtain ⟨z, hz⟩ := hn i
  let D := Localization.Away (mu p ε)
  let u := (IsLocalization.Away.algebraMap_isUnit (S := D) (mu p ε)).unit
  refine ⟨↑((u ^ n)⁻¹) * algebraMap (WittVector p S) D z, ?_⟩
  rw [map_mul, ← RingHom.comp_apply, muWittMap_comp, hz, ← mul_assoc]
  have hu : muWittMap p f hε (↑(u ^ n) : D) = WittVector.map f (mu p ε) ^ n := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact congrArg (· ^ n) (RingHom.congr_fun (muWittMap_comp p f hε) (mu p ε))
  rw [← hu, ← map_mul, Units.inv_mul, map_one, one_mul]

end TauCeti.Perfectoid
