/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Characters of finite-level weights on a product of p-adic integers

Pairing a weight modulo a power of the prime with the reduction of a vector gives
a continuous character via a chosen root of unity. The coordinate generators read
off the entries of the weight. In particular, a nonzero weight supplies a nontrivial
eigenvalue even if the weight is divisible by the prime.
-/

public section

namespace PadicInt

open Multiplicative

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type*} [Fintype ι]
  {R : Type*} [CommRing R] [TopologicalSpace R] {ζ : R}

/-- The character of the fractional weight `w / pⁿ` on the p-adic lattice. -/
noncomputable def weightCharacter (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n)) :
    Multiplicative (ι → ℤ_[p]) →ₜ* R where
  toFun g := AddChar.zmodChar _ hζ (∑ i, w i * toZModPow n (g.toAdd i))
  map_one' := by simp
  map_mul' g h := by simp [mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
  continuous_toFun := by
    refine (continuous_of_discreteTopology (f := AddChar.zmodChar _ hζ)).comp ?_
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_toZModPow n).comp ((continuous_apply i).comp continuous_toAdd))

/-- Evaluation by the finite dot product. -/
theorem weightCharacter_apply (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n))
    (g : Multiplicative (ι → ℤ_[p])) : weightCharacter hζ w g =
      AddChar.zmodChar _ hζ (∑ i, w i * toZModPow n (g.toAdd i)) := (rfl)

/-- Every value of a level-`n` character has order dividing `pⁿ`. -/
theorem weightCharacter_pow (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n))
    (g : Multiplicative (ι → ℤ_[p])) : weightCharacter hζ w g ^ (p ^ n) = 1 := by
  change (ζ ^ (∑ i, w i * toZModPow n (g.toAdd i)).val) ^ (p ^ n) = 1
  rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

/-- The coordinate generator acts through the corresponding entry of the weight. -/
theorem weightCharacter_single [DecidableEq ι] (hζ : ζ ^ (p ^ n) = 1)
    (w : ι → ZMod (p ^ n)) (i : ι) :
    weightCharacter hζ w (ofAdd (Pi.single i 1)) = ζ ^ (w i).val := by
  change AddChar.zmodChar _ hζ (∑ j, w j * toZModPow n ((Pi.single i 1 : ι → ℤ_[p]) j)) = _
  rw [Finset.sum_eq_single i]
  · simp [AddChar.zmodChar_apply]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- A nonzero weight yields a nontrivial value on a coordinate generator. -/
theorem exists_weightCharacter_single_ne_one [DecidableEq ι] (hζ : IsPrimitiveRoot ζ (p ^ n))
    {w : ι → ZMod (p ^ n)} (hw : w ≠ 0) :
    ∃ i, weightCharacter hζ.pow_eq_one w (ofAdd (Pi.single i 1)) ≠ 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  refine ⟨i, ?_⟩
  rw [weightCharacter_single]
  exact hζ.pow_ne_one_of_pos_of_lt (mt (ZMod.val_eq_zero _).mp hi) (ZMod.val_lt _)

/-- Products of weight spaces have the sum character. -/
theorem weightCharacter_add (hζ : ζ ^ (p ^ n) = 1) (u w : ι → ZMod (p ^ n))
    (g : Multiplicative (ι → ℤ_[p])) :
    weightCharacter hζ (u + w) g = weightCharacter hζ u g * weightCharacter hζ w g := by
  simp [weightCharacter_apply, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- Compatibility of the characters with a change of denominator and compatible roots. -/
theorem weightCharacter_change_level {m : ℕ} (hm : m ≤ n)
    (hζ : ζ ^ (p ^ n) = 1) (w : ι → ZMod (p ^ n)) :
    weightCharacter hζ ((p ^ (n - m) : ℕ) • w) =
      weightCharacter (p := p) (n := m) (ζ := ζ ^ (p ^ (n - m)))
        (by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hm, hζ])
        (fun i ↦ (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))) (w i)) := by
  ext g
  let c := ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))
  let b := ∑ i, w i * toZModPow n (g.toAdd i)
  have he : (∑ i, c (w i) * toZModPow m (g.toAdd i)) = c b := by
    simp only [b, map_sum, map_mul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (c (w i) * ·) (cast_toZModPow m n hm _).symm
  have hv : c b = (b.val : ZMod (p ^ m)) := ZMod.cast_eq_val b
  have ht : (∑ i, ((p ^ (n - m) : ℕ) • w) i * toZModPow n (g.toAdd i)) =
      ((p ^ (n - m) * b.val : ℕ) : ZMod (p ^ n)) := by
    simp only [Pi.smul_apply, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum,
      Nat.cast_mul, ZMod.natCast_zmod_val, b]
  rw [weightCharacter_apply, weightCharacter_apply, ht, he, hv, AddChar.zmodChar_apply',
    AddChar.zmodChar_apply', pow_mul]

end PadicInt
