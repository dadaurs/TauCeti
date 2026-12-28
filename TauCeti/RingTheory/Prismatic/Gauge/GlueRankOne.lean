/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueLine

/-!
# Rank-one algebraic F-gauges

Gluing a shifted free line by a unit times Frobenius gives the integral
model of a rank-one modification, as in Bhatt, *Prismatic F-gauges*,
Examples 3.4.14 and 4.3.3. We calculate the two maps of Remark 4.3.5
at every filtration index.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.line

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {W : Type*} [CommRing W] (p : ℕ) (s : ℤ) (σ : W ≃+* W) (a : Wˣ)

/-- The gluing is `x ↦ a * σ(x)` in the distinguished bases of the two ends. -/
def gluing : (line W p s).Gluing σ W W where
  tEnd := tEnd W p s
  uEnd := uEnd W p s
  τ := σ.toSemilinearEquiv.trans (LinearEquiv.smulOfUnit a)

theorem gluing_tEnd : (gluing p s σ a).tEnd = tEnd W p s := by rfl

theorem gluing_apply (x : W) : (gluing p s σ a).τ x = a.val * σ x := by rfl

theorem gluing_tEnd_ι (i : ℤ) (x : W) :
    (gluing p s σ a).tEnd.ι i x = (p : W) ^ (i - s).toNat * x :=
  tEnd_ι W p s i x

theorem gluing_uEnd_ι (i : ℤ) (x : W) :
    (gluing p s σ a).uEnd.ι i x = (p : W) ^ (s - i).toNat * x :=
  uEnd_ι W p s i x

/-- On the effective side the semilinear map carries a positive power of p. -/
theorem dividedFrobenius_apply (i : ℤ) (x : W) :
    (gluing p s σ a).dividedFrobenius i x = (p : W) ^ (s - i).toNat * (a.val * σ x) := by
  rw [Diagram.Gluing.dividedFrobenius_apply, gluing_uEnd_ι, gluing_apply,
    map_mul, map_pow, map_natCast, mul_left_comm]

/-- The difference map attached to a rank-one gluing. -/
theorem difference_apply (i : ℤ) (x : W) :
    (gluing p s σ a).difference i x =
      (p : W) ^ (i - s).toNat * x - (p : W) ^ (s - i).toNat * (a.val * σ x) := by
  rw [Diagram.Gluing.difference_apply, gluing_tEnd_ι,
    ← Diagram.Gluing.dividedFrobenius_apply, dividedFrobenius_apply]

theorem difference_same (x : W) :
    (gluing p s σ a).difference s x = x - a.val * σ x := by
  rw [difference_apply]
  simp

theorem difference_of_le {i : ℤ} (h : i ≤ s) (x : W) :
    (gluing p s σ a).difference i x = x - (p : W) ^ (s - i).toNat * (a.val * σ x) := by
  rw [difference_apply, show (i - s).toNat = 0 by omega, pow_zero, one_mul]

theorem difference_of_ge {i : ℤ} (h : s ≤ i) (x : W) :
    (gluing p s σ a).difference i x = (p : W) ^ (i - s).toNat * x - a.val * σ x := by
  rw [difference_apply, show (s - i).toNat = 0 by omega, pow_zero, one_mul]

/-- In degree zero the twist of index `1` contributes multiplication by p. -/
theorem minus_one_dividedFrobenius (x : W) :
    (gluing p 1 σ 1).dividedFrobenius 0 x = (p : W) * σ x := by
  rw [dividedFrobenius_apply, show (1 - 0 : ℤ).toNat = 1 by decide, pow_one,
    Units.val_one, one_mul]

end TauCeti.Prismatic.Gauge.line
