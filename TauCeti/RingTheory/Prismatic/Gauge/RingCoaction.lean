/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingRees

/-!
# The grading and the multiplicative group

The universal change of trivialization has parameter the Laurent
indeterminate. Its weight spaces recover the actual graded pieces, also
over a finite field where rescaling by rational points alone may not
distinguish different weights.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open LaurentPolynomial

variable (W : Type*) [CommRing W] (p : ℕ)

private theorem C_mul_T_mul_C_mul_T {A : Type*} [CommRing A]
    (x y : A) (i j : ℤ) :
    C x * T i * (C y * T j) = C (x * y) * T (i + j) := by
  rw [map_mul, T_add, mul_mul_mul_comm]

private theorem C_mul_T_pow {A : Type*} [CommRing A]
    (x : A) (i : ℤ) (n : ℕ) :
    (C x * T i) ^ n = C (x ^ n) * T (n * i) := by
  rw [mul_pow, map_pow, T_pow, mul_comm (n : ℤ)]

/-- The coaction for the two opposite weights of the gauge coordinates. -/
def coact : ReesRing W p →ₐ[W] LaurentPolynomial (ReesRing W p) :=
  lift p (C (t W p) * T 1) (C (u W p) * T (-1)) (by
    rw [C_mul_T_mul_C_mul_T, t_mul_u, map_natCast,
      add_neg_cancel, T_zero, mul_one])

@[simp]
theorem coact_t : coact W p (t W p) = C (t W p) * T 1 := lift_t _ _ _ _

@[simp]
theorem coact_u : coact W p (u W p) = C (u W p) * T (-1) := lift_u _ _ _ _

theorem coact_monomial (i : ℤ) :
    coact W p (monomial W p i) = AddMonoidAlgebra.single i (monomial W p i) := by
  rw [single_eq_C_mul_T]
  obtain ⟨j, rfl⟩ := neg_surjective i
  rw [monomial_neg, map_mul, map_pow, map_pow, coact_t, coact_u,
    C_mul_T_pow, C_mul_T_pow, C_mul_T_mul_C_mul_T]
  congr 2
  simp
  omega

/-- Coefficients of the universal rescaling are the homogeneous projectors. -/
theorem coeff_coact (x : ReesRing W p) (i : ℤ) :
    (coact W p x).coeff i = DirectSum.decompose (piece W p) x i := by
  rw [decompose_piece]
  induction x using monomial_induction W p with
  | term a j =>
    rw [map_smul, coact_monomial, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.coeff_single, map_smul, read_monomial, Finsupp.smul_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split
    · subst j; simp
    · simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hx, hy, map_add, add_apply, add_smul]

theorem mem_piece_iff_coact (i : ℤ) (x : ReesRing W p) :
    x ∈ piece W p i ↔ coact W p x = C x * T i := by
  rw [← single_eq_C_mul_T]
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := (mem_piece_iff W p _ _).mp hx
    rw [map_smul, coact_monomial, AddMonoidAlgebra.smul_single]
  · intro hx
    have he := coeff_coact W p x i
    rw [hx, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, decompose_piece] at he
    exact (mem_piece_iff W p _ _).mpr ⟨_, he.symm⟩

/-- The invariants are precisely the coefficient ring. -/
theorem coact_eq_C_iff (x : ReesRing W p) :
    coact W p x = C x ↔ x ∈ Set.range (algebraMap W (ReesRing W p)) := by
  simpa [Algebra.algebraMap_eq_smul_one, Set.mem_range] using
    (mem_piece_iff_coact W p 0 x).symm.trans (mem_piece_iff W p 0 x)

end TauCeti.Prismatic.Gauge
