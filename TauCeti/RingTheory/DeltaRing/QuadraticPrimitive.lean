/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.Tactic.Ring

/-!
# An integral primitive for the product cocycle of a delta ring

For a delta ring in which p lies in the Jacobson radical, the multiplication
pairing is a coboundary on the underlying additive group. At p equal to two
the primitive is the delta operation itself. At odd primes it is minus half
the square. The formula is natural in delta maps and applies to degree-one
cup squares in cosimplicial delta algebras.
-/

public noncomputable section

namespace TauCeti.DeltaRing

variable (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B]

/-- A primitive for multiplication on the additive group of a delta ring. -/
@[expose] def quadraticPrimitive (x : A) : A :=
  if p = 2 then delta p x else -(Ring.inverse (2 : A) * x ^ 2)

@[simp] theorem quadraticPrimitive_two [DeltaRing 2 A] (x : A) :
    quadraticPrimitive 2 x = delta 2 x := ite_eq_left rfl

@[simp] theorem quadraticPrimitive_zero : quadraticPrimitive p (0 : A) = 0 := by
  simp [quadraticPrimitive]

variable {p} [Fact p.Prime] (hp : (p : A) ∈ _root_.Ring.jacobson A)

include hp in
omit [DeltaRing p A] in
theorem isUnit_two_of_ne_two (hne : p ≠ 2) : IsUnit (2 : A) := by
  simpa only [Nat.cast_ofNat] using Ring.isUnit_natCast_of_coprime_of_mem_jacobson hp
    ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hne)

include hp in
theorem quadraticPrimitive_add (x y : A) :
    quadraticPrimitive p (x + y) =
      quadraticPrimitive p x + quadraticPrimitive p y - x * y := by
  by_cases h : p = 2
  · subst p
    rw [quadraticPrimitive_two, quadraticPrimitive_two, quadraticPrimitive_two,
      delta_add, addCorrection_two, sub_eq_add_neg]
  · simp only [quadraticPrimitive, ite_eq_right h]
    have e := Ring.mul_inverse_cancel (2 : A) (isUnit_two_of_ne_two hp h)
    calc
      _ = -(Ring.inverse (2 : A) * x ^ 2) + -(Ring.inverse (2 : A) * y ^ 2) -
          2 * Ring.inverse (2 : A) * (x * y) := by ring
      _ = _ := by rw [e, one_mul]

include hp in
theorem IsDeltaMap.map_quadraticPrimitive {f : A →+* B} (hf : IsDeltaMap p f) (x : A) :
    f (quadraticPrimitive p x) = quadraticPrimitive p (f x) := by
  by_cases h : p = 2
  · subst p
    rw [quadraticPrimitive_two, quadraticPrimitive_two, hf.map_delta]
  · have hu := isUnit_two_of_ne_two hp h
    have htwo : f 2 = (2 : B) := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    have hv : IsUnit (2 : B) := htwo ▸ hu.map f
    have he : f (Ring.inverse (2 : A)) = Ring.inverse (2 : B) := by
      apply hv.mul_right_cancel
      rw [Ring.inverse_mul_cancel _ hv, ← htwo, ← map_mul,
        Ring.inverse_mul_cancel _ hu, map_one]
    simp only [quadraticPrimitive, ite_eq_right h, map_neg, map_mul, map_pow, he]

end TauCeti.DeltaRing
