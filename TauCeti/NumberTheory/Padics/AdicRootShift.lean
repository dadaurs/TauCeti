/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicRootWeight

/-!
# Shifting the compatible root system

Replacing the initial parameter q by q^p shifts the denominator levels.
Multiplication by p on the fractional exponent lattice is invertible and
identifies the shifted characters with the original ones.
-/

public noncomputable section

namespace PadicInt.AdicRoots

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  (u : AdicRoots p I)

/-- Prepend q^p to the tower of roots. -/
def shift : AdicRoots p I where
  q n := Nat.casesOn n (u.q 0 ^ p) u.q
  step n := by cases n with
    | zero => rfl
    | succ n => exact u.step n
  prime_mem := u.prime_mem
  sub_mem := by
    change (↑(u.q 0 ^ p) : R) - 1 ∈ I
    rw [Units.val_pow_eq_pow_val]
    exact I.mem_of_dvd (sub_one_dvd_pow_sub_one _ _) u.sub_mem

omit [Fact p.Prime] in
theorem shift_zero : u.shift.q 0 = u.q 0 ^ p := (rfl)

omit [Fact p.Prime] in
theorem shift_succ (n : ℕ) : u.shift.q (n + 1) = u.q n := (rfl)

local notation "L[" k "]" => Localization.Away (k : ℤ)

/-- Multiplying fractional exponents by p is an additive automorphism. -/
def scaleExponent (p : ℕ) (ι : Type*) : (ι → L[p]) ≃+ (ι → L[p]) :=
  let e := (IsLocalization.Away.algebraMap_isUnit (S := L[p]) (p : ℤ)).unit
  AddEquiv.piCongrRight (fun _ ↦ (LinearEquiv.smulOfUnit (M := L[p]) e).toAddEquiv)

omit [Fact p.Prime] in
theorem scaleExponent_apply {ι : Type*} (x : ι → L[p]) (i : ι) :
    scaleExponent p ι x i = algebraMap ℤ L[p] (p : ℤ) * x i := (rfl)

variable [IsAdicComplete I R] [t : TopologicalSpace R]
  (ht : t = I.adicTopology) (hI : I.FG) [T2Space R]

include ht hI in
theorem shift_power (n : ℕ) : u.shift.power (n + 1) = u.power n := by
  apply denseRange_natCast.equalizer (u.shift.continuous_power ht hI _)
    (u.continuous_power ht hI _)
  funext a
  simp [power_natCast, shift_succ]

theorem shift_weight {ι : Type*} [Fintype ι] (x : ι → L[p]) :
    u.shift.weight ht hI x = u.weight ht hI (scaleExponent p ι x) := by
  let a := LaurentWeightPresentation.choose (scaleExponent p ι x)
  let b : LaurentWeightPresentation p x := ⟨a.level + 1, a.num, fun i ↦ by
    rw [a.spec, scaleExponent_apply, pow_succ, map_mul, mul_assoc]⟩
  rw [u.shift.weight_eq ht hI b, u.weight_eq ht hI a]
  ext g
  rw [weightAt_apply, weightAt_apply]
  change u.shift.power (a.level + 1) _ = _
  rw [u.shift_power ht hI]

end PadicInt.AdicRoots
