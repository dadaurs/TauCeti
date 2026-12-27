/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Ideal.Basic

/-!
# Integrality of solutions to Frobenius systems

Let a perfect valuation ring sit in a perfect field of characteristic p. A finite
system of the form φ(x) = A x + b with integral Witt coefficients has only integral
Witt solutions. At the zeroth coordinate, a largest valuation greater than one
would strictly increase under Frobenius. Subtract integral lifts and divide by p
to obtain another system with the same matrix.
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R k Γ ι : Type*} [CommRing R] [Field k] [CharP k p]
  [LinearOrderedCommGroupWithZero Γ] [Fintype ι]
  (f : R →+* k) (v : Valuation k Γ) (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1)
  (A : ι → ι → WittVector p R)

include hv in
private theorem constantCoeff_mem_range_of_frobenius_eq
    (x : ι → WittVector p k) (b : ι → WittVector p R)
    (h : ∀ i, frobenius (x i) = (∑ j, map f (A i j) * x j) + map f (b i)) (i : ι) :
    constantCoeff (x i) ∈ Set.range f := by
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image (fun j ↦ v (constantCoeff (x j)))
    ⟨i, Finset.mem_univ _⟩
  rw [hv]
  refine (hm i (Finset.mem_univ i)).trans ?_
  by_contra! hl
  have hlt := pow_lt_pow_right₀ hl (Fact.out : p.Prime).one_lt
  have he : constantCoeff (x m) ^ p = constantCoeff (frobenius (x m)) :=
    (coeff_frobenius_charP p (x m) 0).symm
  rw [pow_one, ← map_pow, he, h m, map_add, map_sum] at hlt
  refine hlt.not_ge ((v.map_add _ _).trans (max_le (v.map_sum_le ?_) ?_))
  · intro j _
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((hv _).mp ⟨_, (map_coeff f (A m j) 0).symm⟩)).trans
      (hm j (Finset.mem_univ _))
  · exact ((hv _).mp ⟨_, (map_coeff f (b m) 0).symm⟩).trans hl.le

variable [CharP R p] [PerfectRing R p] [PerfectRing k p] (hf : Function.Injective f)

include hv hf in
private theorem exists_integral_step_of_frobenius_eq
    (x : ι → WittVector p k) (b : ι → WittVector p R)
    (h : ∀ i, frobenius (x i) = (∑ j, map f (A i j) * x j) + map f (b i)) :
    ∃ (z : ι → WittVector p R) (y : ι → WittVector p k) (c : ι → WittVector p R),
      (∀ i, x i = map f (z i) + p * y i) ∧
      ∀ i, frobenius (y i) = (∑ j, map f (A i j) * y j) + map f (c i) := by
  choose a ha using constantCoeff_mem_range_of_frobenius_eq f v hv A x b h
  choose z hz using fun i ↦ constantCoeff_surjective p (a i)
  have hd (i : ι) : (p : WittVector p k) ∣ x i - map f (z i) := by
    rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      constantCoeff_apply (map f _), map_coeff, ← constantCoeff_apply, hz, ha]
  choose y hy using hd
  have hx (i : ι) : x i = map f (z i) + p * y i := by
    rw [← hy, add_sub_cancel]
  let d (i : ι) := (∑ j, A i j * z j) + b i - frobenius (z i)
  have he (i : ι) : map f (d i) =
      p * (frobenius (y i) - ∑ j, map f (A i j) * y j) := by
    have hi := h i
    simp only [hx, map_add, map_mul, map_natCast, mul_add, Finset.sum_add_distrib,
      mul_left_comm (map f _) (p : WittVector p k), ← Finset.mul_sum] at hi
    simp only [d, map_sub, map_add, map_sum, map_mul, map_frobenius]
    linear_combination -hi
  have hd' (i : ι) : (p : WittVector p R) ∣ d i :=
    (natCast_dvd_map_iff (CharP.cast_eq_zero R p) hf).mp ⟨_, he i⟩
  choose c hc using hd'
  refine ⟨z, y, c, hx, fun i ↦ ?_⟩
  have hi := he i
  rw [hc, map_mul, map_natCast] at hi
  rw [mul_left_cancel₀ (p_ne_zero p k) hi, add_sub_cancel]

include hv hf in
/-- Every solution of an integral affine Frobenius system is integral, with no
invertibility requirement on the matrix. -/
theorem mem_range_map_of_frobenius_eq_sum_mul_add
    (x : ι → WittVector p k) (b : ι → WittVector p R)
    (h : ∀ i, frobenius (x i) = (∑ j, map f (A i j) * x j) + map f (b i)) (i : ι) :
    x i ∈ Set.range (map f) := by
  have happ (n : ℕ) : ∃ z : WittVector p R, (p : WittVector p k) ^ n ∣ x i - map f z := by
    induction n generalizing b x with
    | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
    | succ n ih =>
      obtain ⟨z, y, c, hx, hy⟩ := exists_integral_step_of_frobenius_eq f v hv A hf x b h
      obtain ⟨w, hw⟩ := ih y c hy
      refine ⟨z i + p * w, ?_⟩
      rw [hx, map_add, map_mul, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hw
  rw [mem_range_map_iff]
  intro n
  obtain ⟨z, hz⟩ := happ (n + 1)
  rw [← Ideal.mem_span_singleton, ← ker_truncate, RingHom.mem_ker, map_sub, sub_eq_zero] at hz
  refine ⟨z.coeff n, ?_⟩
  have he := congrArg (TruncatedWittVector.coeff (⟨n, Nat.lt_succ_self _⟩ : Fin (n + 1))) hz
  simpa only [coeff_truncate, map_coeff] using he.symm

end WittVector
