/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# A common multiple for differences of prime-power roots from one

For a fixed primitive root of prime order, its difference from one is divisible by
the difference from one of every nontrivial root of power-of-that-prime order.
-/

public section

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} {ζ r : R}

/-- A nontrivial root of `p`-power order generates a subgroup containing every
`p`-th root of unity. -/
theorem exists_pow_eq_of_prime_pow (hp : p.Prime) (hζ : ζ ^ p = 1)
    {n : ℕ} (hr : r ^ (p ^ n) = 1) (hne : r ≠ 1) : ∃ a : ℕ, r ^ a = ζ := by
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hr)
  have hpos : 0 < m := Nat.pos_of_ne_zero fun h ↦
    hne (orderOf_eq_one_iff.mp (by rw [hm, h, pow_zero]))
  have hd : p ∣ orderOf r := by
    rw [hm]
    exact dvd_pow_self _ hpos.ne'
  have : NeZero (orderOf r) := ⟨hm.symm ▸ pow_ne_zero m hp.ne_zero⟩
  obtain ⟨a, _, ha⟩ := (IsPrimitiveRoot.orderOf r).eq_pow_of_pow_eq_one
    ((IsPrimitiveRoot.orderOf ζ).pow_eq_one_iff_dvd _ |>.mpr
      ((orderOf_dvd_of_pow_eq_one hζ).trans hd))
  exact ⟨a, ha⟩

/-- The annihilator `ζ - 1` works uniformly in the order of the nontrivial root `r`. -/
theorem sub_one_dvd_sub_one_of_prime_pow (hζ : IsPrimitiveRoot ζ p) (hp : p.Prime)
    {n : ℕ} (hr : r ^ (p ^ n) = 1) (hne : r ≠ 1) : r - 1 ∣ ζ - 1 := by
  obtain ⟨a, ha⟩ := exists_pow_eq_of_prime_pow hp hζ.pow_eq_one hr hne
  rw [← ha]
  exact sub_one_dvd_pow_sub_one _ _

end IsPrimitiveRoot
