/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Laurent polynomials as a gluing of `R[T]` and `R[T⁻¹]`

The two subalgebras `R[T]` and `R[T⁻¹]` of `R[T;T⁻¹]` span it, and they meet in the constants.
Here an element of `R[T⁻¹]` is written as `invert (toLaurent Q)` for a polynomial `Q`.

* `LaurentPolynomial.exists_eq_toLaurent_add_T_mul_invert_toLaurent`: every Laurent polynomial is
  the sum of a polynomial in `T` and of `T⁻¹` times a polynomial in `T⁻¹`.
* `LaurentPolynomial.toLaurent_eq_invert_toLaurent_iff`: a polynomial in `T` which is equal to a
  polynomial in `T⁻¹` is a constant.

These are the computations of the two cohomology groups of the structure sheaf of the projective
line over `R` for its standard cover. For monoid algebras of linearly ordered groups in place of
Laurent polynomials, see `AddMonoidAlgebra.laurentGluing`.
-/

public section

open Polynomial LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [CommSemiring R]

/-- Every Laurent polynomial is the sum of a polynomial in `T` and of `T⁻¹` times a polynomial in
`T⁻¹`: its parts of nonnegative and of negative exponents. -/
theorem exists_eq_toLaurent_add_T_mul_invert_toLaurent (w : R[T;T⁻¹]) :
    ∃ P Q : R[X], w = toLaurent P + T (-1) * invert (toLaurent Q) := by
  refine ⟨trunc w, (trunc (invert w)).divX, LaurentPolynomial.ext fun n ↦ ?_⟩
  rw [AddMonoidAlgebra.coeff_add, add_apply, T_mul, coeff_mul_T, invert_apply]
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -(n - -1) = m := ⟨(-(n - -1)).toNat, by lia⟩
    rw [coeff_toLaurent_eq_zero_of_neg _ hn, zero_add, hm, coeff_toLaurent_natCast,
      coeff_divX, coeff_trunc, invert_apply]
    congr 1
    lia
  · lift n to ℕ using hn
    rw [coeff_toLaurent_natCast, coeff_trunc, coeff_toLaurent_eq_zero_of_neg _ (by lia), add_zero]

/-- A polynomial in `T` is equal to a polynomial in `T⁻¹` if and only if both are the same
constant. -/
theorem toLaurent_eq_invert_toLaurent_iff {P Q : R[X]} :
    toLaurent P = invert (toLaurent Q) ↔ ∃ r, P = Polynomial.C r ∧ Q = Polynomial.C r := by
  refine ⟨fun h ↦ ?_, by rintro ⟨r, rfl, rfl⟩; simp⟩
  have hc (n : ℤ) : (toLaurent P).coeff n = (toLaurent Q).coeff (-n) := by
    rw [h, invert_apply]
  have h0 : Q.coeff 0 = P.coeff 0 := by
    simpa [← coeff_toLaurent_natCast] using (hc 0).symm
  refine ⟨P.coeff 0, ?_, ?_⟩ <;> ext n <;> rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← coeff_toLaurent_natCast, hc, coeff_toLaurent_eq_zero_of_neg _ (by lia),
      Polynomial.coeff_C_of_ne_zero hn]
  · simpa using h0
  · rw [← coeff_toLaurent_natCast, ← neg_neg (n : ℤ), ← hc,
      coeff_toLaurent_eq_zero_of_neg _ (by lia), Polynomial.coeff_C_of_ne_zero hn]

end LaurentPolynomial
