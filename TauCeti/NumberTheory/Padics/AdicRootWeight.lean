/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicRoots
public import TauCeti.NumberTheory.Padics.IntegralLaurent

/-!
# Characters of Laurent monomials with p-power denominators

The p-adic action uses the root at any common denominator. Raising the denominator
does not change the character. Integral exponents recover the original dilation.
-/

public noncomputable section

namespace PadicInt.AdicRoots

open Multiplicative

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (u : AdicRoots p I)
  (ht : t = I.adicTopology) (hI : I.FG) {ι : Type*} [Fintype ι]

local notation "Γ" => Multiplicative (ι → ℤ_[p])

variable {x : ι → Localization.Away (p : ℤ)}

/-- The weight computed from a particular choice of denominator. -/
def weightAt (a : LaurentWeightPresentation p x) : Γ →ₜ* R where
  toFun g := u.power a.level (∑ i, (a.num i : ℤ_[p]) * g.toAdd i)
  map_one' := by simpa using u.power_natCast a.level 0
  map_mul' g h := by simp [mul_add, Finset.sum_add_distrib, power_add]
  continuous_toFun := (u.continuous_power ht hI a.level).comp
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_toAdd))

theorem weightAt_apply (a : LaurentWeightPresentation p x) (g : Γ) :
    u.weightAt ht hI a g = u.power a.level (∑ i, (a.num i : ℤ_[p]) * g.toAdd i) := (rfl)

/-- The continuous weight of a fractional monomial. -/
def weight (x : ι → Localization.Away (p : ℤ)) :=
  u.weightAt ht hI (LaurentWeightPresentation.choose x)

variable [T2Space R]

theorem weightAt_raise (a : LaurentWeightPresentation p x) {n : ℕ} (h : a.level ≤ n) :
    u.weightAt ht hI (a.raise h) = u.weightAt ht hI a := by
  ext g
  simp [weightAt_apply, LaurentWeightPresentation.raise, mul_assoc, ← Finset.mul_sum,
    u.power_change ht hI h]

theorem weight_eq (a : LaurentWeightPresentation p x) :
    u.weight ht hI x = u.weightAt ht hI a := by
  let b := LaurentWeightPresentation.choose x
  have ha : a.level ≤ max a.level b.level := le_max_left _ _
  have hb : b.level ≤ max a.level b.level := le_max_right _ _
  change u.weightAt ht hI b = _
  rw [← u.weightAt_raise ht hI b hb, ← u.weightAt_raise ht hI a ha,
    LaurentWeightPresentation.eq_of_level_eq (b.raise hb) (a.raise ha) rfl]

theorem weight_single [DecidableEq ι] (a : LaurentWeightPresentation p x) (i : ι) :
    u.weight ht hI x (ofAdd (Pi.single i 1)) = (↑(u.q a.level ^ a.num i) : R) := by
  rw [u.weight_eq ht hI a, weightAt_apply]
  change u.power a.level (∑ j, (a.num j : ℤ_[p]) * (Pi.single i 1 : ι → ℤ_[p]) j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one, power_intCast]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem weight_add (x y : ι → Localization.Away (p : ℤ)) (g : Γ) :
    u.weight ht hI (x + y) g = u.weight ht hI x g * u.weight ht hI y g := by
  let a := LaurentWeightPresentation.choose x
  let b := LaurentWeightPresentation.choose y
  have ha : a.level ≤ max a.level b.level := le_max_left _ _
  have hb : b.level ≤ max a.level b.level := le_max_right _ _
  rw [u.weight_eq ht hI ((a.raise ha).add (b.raise hb) rfl),
    u.weight_eq ht hI (a.raise ha), u.weight_eq ht hI (b.raise hb)]
  simp [weightAt_apply, LaurentWeightPresentation.add, LaurentWeightPresentation.raise,
    add_mul, Finset.sum_add_distrib, power_add]

theorem weight_integral (z : ι → ℤ) :
    u.weight ht hI (integralExponent p ι z) = adicWeight ht u.prime_mem u.sub_mem z := by
  have e := denseRange_natCast.equalizer (u.continuous_power ht hI 0)
    (continuous_adicPower u.prime_mem u.sub_mem ht) (by
      funext a
      simp [power_natCast, adicPower_natCast])
  rw [u.weight_eq ht hI ⟨0, z, by simp [integralExponent_apply]⟩]
  ext g
  rw [weightAt_apply, adicWeight_apply, ← e]

theorem weight_zero (g : Γ) : u.weight ht hI 0 g = 1 := by
  rw [← (integralExponent p ι).map_zero, u.weight_integral ht hI, adicWeight_apply]
  simpa using adicPower_natCast u.prime_mem u.sub_mem 0

end PadicInt.AdicRoots
