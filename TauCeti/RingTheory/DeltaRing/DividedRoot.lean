/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Distinguished

import TauCeti.RingTheory.Jacobson.Basic

/-!
# Successive Frobenius denominators of a root coordinate

Suppose `x ^ p = d * y` and `δ x = c * y` for a distinguished element `d`,
with `p` and `d` in the Jacobson radical. The product rule expresses `δ (x ^ p)`
as a multiple of `y ^ p` with coefficient in the radical. Applying the same rule
to `d * y` gives a unit `u` such that `φ d * δ y = u * y ^ p`. Thus
`z = u⁻¹ * δ y` satisfies the original relations with `d, x, c, y` replaced by
`φ d, y, u, z`. The construction commutes with maps of δ-rings.

For the root coordinate in Bhatt and Scholze, *Prisms and prismatic cohomology*,
§12.2, the first step has `d = [p]_q` and `c = 0`. The recursion requires no
regularity of `p` or the iterated Frobenius images of `d`.
-/

public noncomputable section

namespace TauCeti.DeltaRing

variable {A B : Type*} [CommRing A] [CommRing B] {p : ℕ}

private def rootPowerCoeff (p : ℕ) (d c : A) : ℕ → A
  | 0 => 0
  | n + 1 => d ^ n * c + (d + p * c) * rootPowerCoeff p d c n

private theorem map_rootPowerCoeff (f : A →+* B) (d c : A) (n : ℕ) :
    f (rootPowerCoeff p d c n) = rootPowerCoeff p (f d) (f c) n := by
  induction n with
  | zero => simp [rootPowerCoeff]
  | succ n ih => rw [rootPowerCoeff, rootPowerCoeff, map_add, map_mul, map_pow, map_mul, map_add,
      map_mul, map_natCast, ih]

variable [DeltaRing p A] {x d y c : A}

private theorem delta_pow_eq_rootPowerCoeff_mul (hx : x ^ p = d * y) (hδ : delta p x = c * y)
    (n : ℕ) : delta p (x ^ n) = rootPowerCoeff p d c n * y ^ n := by
  induction n with
  | zero => simp [rootPowerCoeff]
  | succ n ih =>
    rw [pow_succ, delta_mul, ih, hδ, ← pow_mul, mul_comm n p, pow_mul, hx, mul_pow,
      rootPowerCoeff, pow_succ]
    ring

variable (p) in
/-- The coefficient that converts `y ^ p` to `φ d * δ y`. -/
def rootStepCoeff (d c : A) : A := rootPowerCoeff p d c p - delta p d

omit [DeltaRing p A] in
private theorem pow_add_mul_rootPowerCoeff (n : ℕ) :
    d ^ n + p * rootPowerCoeff p d c n = (d + p * c) ^ n := by
  induction n with
  | zero => simp [rootPowerCoeff]
  | succ n ih =>
    rw [rootPowerCoeff, pow_succ, pow_succ, ← ih]
    ring

/-- The coefficient of the Frobenius of a divided coordinate changes by a
p-th power on passing to the next coordinate. -/
theorem frobenius_add_mul_rootStepCoeff [Fact p.Prime] (d c : A) :
    frobenius p A d + p * rootStepCoeff p d c = (d + p * c) ^ p := by
  rw [frobenius_apply, rootStepCoeff, ← pow_add_mul_rootPowerCoeff]
  ring

/-- The recursion comes from applying `δ` to `x ^ p = d * y`. -/
theorem rootStepCoeff_mul_pow [Fact p.Prime] (hx : x ^ p = d * y) (hδ : delta p x = c * y) :
    rootStepCoeff p d c * y ^ p = frobenius p A d * delta p y := by
  have h := delta_pow_eq_rootPowerCoeff_mul hx hδ p
  rw [hx, delta_mul] at h
  rw [rootStepCoeff, sub_mul, ← h, frobenius_apply]
  ring

/-- The coefficient is a unit since it is congruent to `-δ d` modulo the radical. -/
theorem isUnit_rootStepCoeff [hp : Fact p.Prime] (hd : IsDistinguished p d)
    (hdJ : d ∈ Ring.jacobson A) (hpJ : (p : A) ∈ Ring.jacobson A) (c : A) :
    IsUnit (rootStepCoeff p d c) := by
  have h : rootPowerCoeff p d c p ∈ Ring.jacobson A := by
    suffices h : rootPowerCoeff p d c (p - 1 + 1) ∈ Ring.jacobson A by
      rwa [Nat.sub_add_cancel hp.out.one_le] at h
    rw [rootPowerCoeff]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hdJ _
      (Nat.sub_pos_of_lt hp.out.one_lt)))
      (Ideal.mul_mem_right _ _ (add_mem hdJ (Ideal.mul_mem_right _ _ hpJ)))
  rw [rootStepCoeff, sub_eq_add_neg, add_comm, Ring.isUnit_add_iff_of_mem_jacobson h]
  exact (isDistinguished_iff.mp hd).neg

/-- The next divided coordinate, obtained by dividing `δ y` by a unit. -/
def rootStep (y : A) (hu : IsUnit (rootStepCoeff p d c)) : A :=
  ↑hu.unit⁻¹ * delta p y

/-- The recursion also gives the factorization of the new `δ`-value. -/
theorem delta_eq_mul_rootStep (y : A) (hu : IsUnit (rootStepCoeff p d c)) :
    delta p y = rootStepCoeff p d c * rootStep y hu := by
  have hi : rootStepCoeff p d c * ↑hu.unit⁻¹ = 1 := hu.unit.mul_inv
  rw [rootStep, ← mul_assoc, hi, one_mul]

/-- The new denominator is the Frobenius of the previous one. -/
theorem pow_eq_frobenius_mul_rootStep [Fact p.Prime] (hx : x ^ p = d * y)
    (hδ : delta p x = c * y) (hu : IsUnit (rootStepCoeff p d c)) :
    y ^ p = frobenius p A d * rootStep y hu := by
  apply hu.isRegular.left
  dsimp only
  rw [rootStepCoeff_mul_pow hx hδ, mul_left_comm, ← delta_eq_mul_rootStep]

/-- One step of the divided-coordinate recursion for a distinguished parameter. -/
theorem exists_rootStep [Fact p.Prime] (hx : x ^ p = d * y) (hδ : delta p x = c * y)
    (hd : IsDistinguished p d) (hdJ : d ∈ Ring.jacobson A) (hpJ : (p : A) ∈ Ring.jacobson A) :
    ∃ u z : A, IsUnit u ∧ y ^ p = frobenius p A d * z ∧ delta p y = u * z := by
  have hu := isUnit_rootStepCoeff hd hdJ hpJ c
  exact ⟨_, rootStep y hu, hu, pow_eq_frobenius_mul_rootStep hx hδ hu,
    delta_eq_mul_rootStep y hu⟩

variable [DeltaRing p B] {f : A →+* B} (hf : IsDeltaMap p f)

include hf in
/-- A δ-map preserves the coefficient in the recursion. -/
theorem IsDeltaMap.map_rootStepCoeff (d c : A) :
    f (rootStepCoeff p d c) = rootStepCoeff p (f d) (f c) := by
  rw [rootStepCoeff, map_sub, hf.map_delta, map_rootPowerCoeff, rootStepCoeff]

include hf in
/-- The next coordinate commutes with a δ-map, even without regularity of `φ d`. -/
theorem IsDeltaMap.map_rootStep (y : A) (hu : IsUnit (rootStepCoeff p d c))
    (hv : IsUnit (rootStepCoeff p (f d) (f c))) :
    f (rootStep y hu) = rootStep (f y) hv := by
  apply hv.isRegular.left
  dsimp only
  rw [← delta_eq_mul_rootStep, ← hf.map_rootStepCoeff, ← map_mul, ← delta_eq_mul_rootStep,
    hf.map_delta]

end TauCeti.DeltaRing
