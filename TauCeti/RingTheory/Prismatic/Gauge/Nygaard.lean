/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.WittChart
public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# The Nygaard comparison on a Witt gauge line

The t-end realizes the shifted Nygaard ideals. The divided Frobenius
from the glued u-end and the divided Frobenius defined by the prism
agree up to the specified unit. This identifies the integral difference
map including its sign.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.line

open Ideal Nygaard

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "φ" => WittVector.frobenius (p := p) (R := k)
local notation "J" => span {(p : W)}
local notation "F" => fil φ J
local notation "h" => WittVector.isRegular_natCast (p := p) (R := k)

/-- The t-coordinate realizes the actual Frobenius preimage filtration. -/
theorem witt_range_nygaard (s i : ℤ) (a : Wˣ) :
    LinearMap.range ((witt p k s a).tEnd.ι i) = F (i - s).toNat := by
  rw [witt_tEnd, witt_t_range, Ideal.span_singleton_pow]
  exact (fil_span_singleton_of_ringEquiv (WittVector.frobeniusEquiv p k)
    (map_natCast _ p) _).symm

/-- Identification of the rank-one summand with the shifted Nygaard ideal. -/
def wittStep (s i : ℤ) (a : Wˣ) : W ≃ₗ[W] F (i - s).toNat :=
  (LinearEquiv.ofInjective ((witt p k s a).tEnd.ι i) (by
    rw [witt_tEnd]
    intro x y he
    rw [tEnd_ι, tEnd_ι] at he
    exact ((h).left.pow _) he)).trans (LinearEquiv.ofEq _ _ (witt_range_nygaard p k s i a))

theorem wittStep_apply (s i : ℤ) (a : Wˣ) (x : W) :
    (wittStep p k s i a x : W) = (p : W) ^ (i - s).toNat * x := by
  change (witt p k s a).tEnd.ι i x = _
  rw [witt_tEnd, tEnd_ι]

/-- The divided Frobenius on the rank-one gauge is the prismatic one
multiplied by the gluing unit in every nonnegative relative weight. -/
theorem witt_dividedFrobenius_nygaard {s i : ℤ} (hi : s ≤ i) (a : Wˣ) (x : W) :
    (witt p k s a).dividedFrobenius i x =
      a.val * dividedFrobenius φ h (i - s).toNat (wittStep p k s i a x) := by
  rw [witt_dividedFrobenius, show (s - i).toNat = 0 by omega, pow_zero, one_mul]
  congr 1
  symm
  rw [dividedFrobenius_eq_iff, wittStep_apply, map_mul, map_pow, map_natCast]

theorem witt_difference_nygaard {s i : ℤ} (hi : s ≤ i) (a : Wˣ) (x : W) :
    (witt p k s a).difference i x =
      (wittStep p k s i a x : W) -
        a.val * dividedFrobenius φ h (i - s).toNat (wittStep p k s i a x) := by
  rw [← witt_dividedFrobenius_nygaard p k hi, Diagram.Gluing.difference_apply,
    Diagram.Gluing.dividedFrobenius_apply, wittStep_apply, witt_tEnd, tEnd_ι]

end TauCeti.Prismatic.Gauge.line
