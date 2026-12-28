/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueRankOne
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Field.ZMod

/-!
# Algebraic rank-one F-gauges over a perfect ring

We calculate the gluing and difference maps for the Witt Frobenius,
including the weight-zero line over the prime field and the effective
Breuil–Kisin line of Bhatt, *Prismatic F-gauges*, Definition 4.3.4.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.line

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- A line with Frobenius gluing over `W(k)`. Its generator has index s.
A coefficient equal to one is the Breuil–Kisin twist of weight −s. -/
def witt (s : ℤ) (a : (WittVector p k)ˣ) :
    (line (WittVector p k) p s).Gluing (WittVector.frobeniusEquiv p k)
      (WittVector p k) (WittVector p k) :=
  gluing p s (WittVector.frobeniusEquiv p k) a

theorem witt_tEnd (s : ℤ) (a : (WittVector p k)ˣ) :
    (witt p k s a).tEnd = tEnd (WittVector p k) p s :=
  gluing_tEnd p s (WittVector.frobeniusEquiv p k) a

theorem witt_dividedFrobenius (s i : ℤ) (a : (WittVector p k)ˣ) (x : WittVector p k) :
    (witt p k s a).dividedFrobenius i x =
      (p : WittVector p k) ^ (s - i).toNat * (a.val * WittVector.frobenius x) :=
  dividedFrobenius_apply p s (WittVector.frobeniusEquiv p k) a i x

theorem witt_difference (s i : ℤ) (a : (WittVector p k)ˣ) (x : WittVector p k) :
    (witt p k s a).difference i x =
      (p : WittVector p k) ^ (i - s).toNat * x -
      (p : WittVector p k) ^ (s - i).toNat * (a.val * WittVector.frobenius x) :=
  difference_apply p s (WittVector.frobeniusEquiv p k) a i x

theorem witt_minus_one (x : WittVector p k) :
    (witt p k 1 1).dividedFrobenius 0 x = (p : WittVector p k) * WittVector.frobenius x :=
  minus_one_dividedFrobenius p (WittVector.frobeniusEquiv p k) x

/-- The ordinary equalizer for the untwisted unit is exactly the fixed subgroup. -/
theorem witt_mem_ker_zero_iff (x : WittVector p k) :
    x ∈ ((witt p k 0 1).difference 0).ker ↔ WittVector.frobenius x = x := by
  rw [AddMonoidHom.mem_ker, witt_difference]
  rw [sub_self, Int.toNat_zero, pow_zero, one_mul, Units.val_one, one_mul,
    one_mul, sub_eq_zero, eq_comm]

/-- Over the prime field all Witt vectors lie in this equalizer. -/
theorem witt_difference_zmod_same (s : ℤ) : (witt p (ZMod p) s 1).difference s = 0 := by
  apply AddMonoidHom.ext
  intro x
  rw [witt_difference, WittVector.frobenius_zmodp]
  simp

end TauCeti.Prismatic.Gauge.line
