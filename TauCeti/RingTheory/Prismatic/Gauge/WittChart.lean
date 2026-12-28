/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingRegular
public import TauCeti.RingTheory.Prismatic.Gauge.RingRees
public import TauCeti.RingTheory.Prismatic.Gauge.GlueWitt
public import TauCeti.RingTheory.Prismatic.Gauge.Injective
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# The algebraic gauge chart over a perfect base

For perfect k of characteristic p the two-variable chart identifies with
the extended Rees algebra, and its two coordinate functions cut out Cartier
divisors. Every twisted line defines an honest filtration on each chart.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k

/-- The presentation of the extended Rees algebra from Bhatt (3.3.1). -/
def wittRees : ReesRing W p ≃ₐ[W] pAdicRees W p :=
  reesEquiv W p WittVector.isRegular_natCast.left

theorem witt_regular : IsRegular (t W p) ∧ IsRegular (u W p) :=
  ⟨(regular_t_iff W p).mpr WittVector.isRegular_natCast.left,
    (regular_u_iff W p).mpr WittVector.isRegular_natCast.left⟩

namespace line

theorem witt_t_injective (s i : ℤ) :
    Function.Injective ((line W p s).t i) := by
  intro x y h
  rw [t_apply, t_apply] at h
  split at h
  · exact h
  · rw [nsmul_eq_mul, nsmul_eq_mul] at h
    exact WittVector.isRegular_natCast.left h

theorem witt_ι_injective (s i : ℤ) :
    Function.Injective ((line W p s).tFiber.ι i) :=
  (line W p s).tFiber_injective (witt_t_injective p k s) i

omit [CharP k p] [PerfectRing k p]

/-- On the t-chart a twist has exactly the shifted p-adic filtration. -/
theorem witt_t_range (s i : ℤ) :
    LinearMap.range ((tEnd W p s).ι i) = Ideal.span {(p : W)} ^ (i - s).toNat := by
  rw [Ideal.span_singleton_pow]
  ext x
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, tEnd_ι W p s i y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, tEnd_ι W p s i y⟩

/-- The other chart has the opposite indexing. -/
theorem witt_u_range (s i : ℤ) :
    LinearMap.range ((uEnd W p s).ι i) = Ideal.span {(p : W)} ^ (s - i).toNat := by
  rw [Ideal.span_singleton_pow]
  ext x
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, uEnd_ι W p s i y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, uEnd_ι W p s i y⟩

end line

end TauCeti.Prismatic.Gauge
