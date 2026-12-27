/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.DividedRoot

/-!
# A tower of divided root coordinates

Starting with `x ^ p = d * y` and `δ x = c * y`, the successive coordinates
`x₀ = x`, `x₁ = y`, … satisfy `xₙ ^ p = φⁿ(d) * xₙ₊₁` and
`δ xₙ = cₙ * xₙ₊₁`. The coefficients `cₙ` are units from index one on, so
these latter equations uniquely determine the remaining coordinates. In
particular a map of δ-rings that respects the initial data respects every
coordinate, even when some of the `φⁿ(d)` are zero divisors.

This is the iteration of the root-coordinate calculation for Bhatt and
Scholze, *Prisms and prismatic cohomology*, §12.2.
-/

public noncomputable section

namespace TauCeti.DeltaRing

/-- The initial pair of coordinates and its relations at a distinguished denominator. -/
structure RootDatum (p : ℕ) (A : Type*) [CommRing A] [DeltaRing p A] where
  /-- The denominator. -/
  d : A
  /-- The original root coordinate. -/
  x : A
  /-- The coefficient in the equation for the δ-value of `x`. -/
  c : A
  /-- The first divided coordinate. -/
  y : A
  /-- The denominator is distinguished. -/
  distinguished : IsDistinguished p d
  /-- The denominator lies in the Jacobson radical. -/
  mem_jacobson : d ∈ Ring.jacobson A
  /-- The prime lies in the Jacobson radical. -/
  natCast_mem_jacobson : (p : A) ∈ Ring.jacobson A
  /-- The first divided coordinate divides the power by the denominator. -/
  pow_eq : x ^ p = d * y
  /-- The first divided coordinate also divides the δ-value. -/
  delta_eq : delta p x = c * y

namespace RootDatum

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  (t : RootDatum p A)

private def shift : RootDatum p A := by
  have hJ : frobenius p A t.d ∈ Ring.jacobson A := by
    rw [frobenius_apply]
    exact add_mem (Ideal.pow_mem_of_mem _ t.mem_jacobson _ hp.out.pos)
      (Ideal.mul_mem_right _ _ t.natCast_mem_jacobson)
  have hd : IsDistinguished p (frobenius p A t.d) := by
    apply (isDistinguished_iff_natCast_mem_span_frobenius hJ t.natCast_mem_jacobson).mpr
    have h := Ideal.mem_map_of_mem (frobenius p A) t.distinguished.natCast_mem_span_frobenius
    rwa [Ideal.map_span, Set.image_pair, map_natCast] at h
  have hu := isUnit_rootStepCoeff t.distinguished t.mem_jacobson t.natCast_mem_jacobson t.c
  exact ⟨_, t.y, _, rootStep t.y hu, hd, hJ, t.natCast_mem_jacobson,
    pow_eq_frobenius_mul_rootStep t.pow_eq t.delta_eq hu, delta_eq_mul_rootStep t.y hu⟩

/-- The successive divided coordinates of `t.x`. -/
def coord (n : ℕ) : A := (shift^[n] t).x

/-- The factors relating δ-values to the next coordinate. -/
def coeff (n : ℕ) : A := (shift^[n] t).c

@[simp]
theorem coord_zero : t.coord 0 = t.x := by rfl

@[simp]
theorem coord_one : t.coord 1 = t.y := by rfl

@[simp]
theorem coeff_zero : t.coeff 0 = t.c := by rfl

private theorem shift_iterate_d (n : ℕ) :
    (shift^[n] t).d = (frobenius p A)^[n] t.d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem coord_succ (n : ℕ) : t.coord (n + 1) = (shift^[n] t).y := by
  rw [coord, Function.iterate_succ_apply']
  rfl

/-- Recursion for the coefficients, depending only on `d` and the initial coefficient. -/
theorem coeff_succ (n : ℕ) :
    t.coeff (n + 1) = rootStepCoeff p ((frobenius p A)^[n] t.d) (t.coeff n) := by
  rw [coeff, Function.iterate_succ_apply', ← shift_iterate_d]
  rfl

/-- Only the initial coefficient can be a nonunit. -/
theorem isUnit_coeff_succ (n : ℕ) : IsUnit (t.coeff (n + 1)) := by
  rw [coeff_succ, ← shift_iterate_d]
  exact isUnit_rootStepCoeff (shift^[n] t).distinguished (shift^[n] t).mem_jacobson
    t.natCast_mem_jacobson _

/-- The denominator at the `n`-th step is the `n`-fold Frobenius of `d`. -/
theorem pow_coord (n : ℕ) :
    t.coord n ^ p = (frobenius p A)^[n] t.d * t.coord (n + 1) := by
  rw [coord_succ, ← shift_iterate_d]
  exact (shift^[n] t).pow_eq

/-- The δ-relation determines the next coordinate whenever `n` is positive. -/
theorem delta_coord (n : ℕ) : delta p (t.coord n) = t.coeff n * t.coord (n + 1) := by
  rw [coord_succ]
  exact (shift^[n] t).delta_eq

/-- The two recurrences combine to give a pure p-power coefficient for φ. -/
theorem iterate_frobenius_add_mul_coeff (n : ℕ) :
    (frobenius p A)^[n] t.d + p * t.coeff n = (t.d + p * t.c) ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coeff_succ, Function.iterate_succ_apply', frobenius_add_mul_rootStepCoeff, ih,
      ← pow_mul, ← pow_succ]

/-- The Frobenius formula holds on the entire divided tower. -/
theorem frobenius_coord (n : ℕ) :
    frobenius p A (t.coord n) = (t.d + p * t.c) ^ p ^ n * t.coord (n + 1) := by
  rw [frobenius_apply, t.pow_coord, t.delta_coord, ← mul_assoc, ← add_mul,
    t.iterate_frobenius_add_mul_coeff]

/-- Clearing all denominators across `k` steps of the root tower. -/
theorem pow_pow_coord (n k : ℕ) :
    t.coord n ^ (p ^ k) =
      (∏ i ∈ Finset.range k, ((frobenius p A)^[n + i] t.d) ^ (p ^ (k - 1 - i))) *
        t.coord (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ p k, pow_mul, ih, mul_pow, pow_coord, Finset.prod_range_succ,
      Nat.succ_sub_one, Nat.sub_self, pow_zero, pow_one, Nat.add_succ, ← mul_assoc]
    congr 2
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    rw [← pow_mul, ← pow_succ, show k - 1 - i + 1 = k - i by omega]

/-- The δ-relations for positive indices determine all coordinates after the first two. -/
theorem eq_coord_of_delta (z : ℕ → A) (h0 : z 0 = t.x) (h1 : z 1 = t.y)
    (hδ : ∀ n : ℕ, 0 < n → delta p (z n) = t.coeff n * z (n + 1)) :
    z = t.coord := by
  funext n
  cases n with
  | zero => exact h0.trans t.coord_zero.symm
  | succ n =>
    induction n with
    | zero => exact h1.trans t.coord_one.symm
    | succ n ih =>
      apply (t.isUnit_coeff_succ n).isRegular.left
      dsimp only
      rw [← hδ _ (Nat.succ_pos n), ← delta_coord, ih]

variable {B : Type*} [CommRing B] [DeltaRing p B] (u : RootDatum p B)
  {f : A →+* B} (hf : IsDeltaMap p f) (hd : f t.d = u.d) (hc : f t.c = u.c)

include hf hd hc in
/-- The coefficient sequence is natural under maps of δ-rings. -/
theorem map_coeff (n : ℕ) : f (t.coeff n) = u.coeff n := by
  have hφ : Function.Semiconj f (frobenius p A) (frobenius p B) := hf.map_frobenius
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    rw [coeff_succ, coeff_succ, hf.map_rootStepCoeff, hφ.iterate_right n, hd, ih]

include hf hd hc in
/-- The entire tower is natural under δ-maps carrying the two initial coordinates. -/
theorem map_coord (hx : f t.x = u.x) (hy : f t.y = u.y) (n : ℕ) : f (t.coord n) = u.coord n := by
  have e : (fun k ↦ f (t.coord k)) = u.coord := by
    refine u.eq_coord_of_delta _ (by simpa using hx) (by simpa using hy) (fun k _ ↦ ?_)
    rw [← hf.map_delta, t.delta_coord, map_mul, t.map_coeff u hf hd hc]
  exact congrFun e n

end RootDatum

end TauCeti.DeltaRing
