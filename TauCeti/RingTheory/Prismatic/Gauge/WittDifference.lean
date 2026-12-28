/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Nygaard
public import TauCeti.RingTheory.Prismatic.Gauge.GlueSurjective

/-!
# Integral difference equations on Nygaard ideals of perfect Witt vectors

Transfer the contraction result on a gauge line to the prismatic Nygaard
ideal itself. This includes a gluing unit and requires no inversion of p.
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

/-- Inclusion minus the twisted divided Frobenius, on the Nygaard ideal itself. -/
def nygaardDifference (n : ℕ) (a : Wˣ) : F n →+ W where
  toFun x := (x : W) - a.val * dividedFrobenius φ h n x
  map_zero' := by simp
  map_add' x y := by
    simp only [Submodule.coe_add, map_add, mul_add]
    abel

theorem nygaardDifference_comp_step {s i : ℤ} (hi : s ≤ i) (a : Wˣ) :
    nygaardDifference p k (i - s).toNat a ∘ wittStep p k s i a =
      ⇑((witt p k s a).difference i) :=
  funext fun x ↦ (witt_difference_nygaard p k hi a x).symm

theorem nygaardDifference_bijective_of_lt {s i : ℤ} (hi : s < i) (a : Wˣ) :
    Function.Bijective (nygaardDifference p k (i - s).toNat a) := by
  have hb : Function.Bijective (nygaardDifference p k (i - s).toNat a ∘ wittStep p k s i a) := by
    rw [nygaardDifference_comp_step p k hi.le]
    exact witt_difference_bijective p k a hi.ne'
  constructor
  · intro x y
    obtain ⟨x, rfl⟩ := (wittStep p k s i a).surjective x
    obtain ⟨y, rfl⟩ := (wittStep p k s i a).surjective y
    exact fun he ↦ congrArg (wittStep p k s i a) (hb.1 he)
  · intro y
    obtain ⟨x, hx⟩ := hb.2 y
    exact ⟨_, hx⟩

/-- At positive weights the integral difference equation has a unique solution. -/
theorem nygaardDifference_bijective {n : ℕ} (hn : 0 < n) (a : Wˣ) :
    Function.Bijective (nygaardDifference p k n a) := by
  have he := nygaardDifference_bijective_of_lt p k (show (0 : ℤ) < n by omega) a
  rw [sub_zero, Int.toNat_natCast] at he
  exact he

/-- The additive isomorphism from the positive Nygaard ideal to Witt vectors. -/
def nygaardDifferenceEquiv {n : ℕ} (hn : 0 < n) (a : Wˣ) : F n ≃+ W :=
  AddEquiv.ofBijective _ (nygaardDifference_bijective p k hn a)

/-- The untwisted integral equation, expressed in prismatic terms. -/
theorem existsUnique_sub_dividedFrobenius {n : ℕ} (hn : 0 < n) (y : W) :
    ∃! x : F n, (x : W) - dividedFrobenius φ h n x = y := by
  simpa [nygaardDifference] using (nygaardDifference_bijective p k hn 1).existsUnique y

end TauCeti.Prismatic.Gauge.line
