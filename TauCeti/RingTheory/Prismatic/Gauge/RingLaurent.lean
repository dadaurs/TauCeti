/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingBasis
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Laurent polynomial realization of the p-adic Rees ring

The image of the chart in Laurent polynomials consists exactly of sums
whose coefficient in degree `-i` is divisible by `p ^ max(i, 0)`.
The realization is faithful precisely when p is regular in the base.
This gives the ordinary algebra identification in Bhatt, Construction 3.3.1.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open LaurentPolynomial

variable (W : Type*) [CommRing W] (p : ℕ)

/-- Inverting the positive-degree coordinate sets `u = p t⁻¹`. -/
def laurent : ReesRing W p →ₐ[W] LaurentPolynomial W :=
  lift p (T 1) ((p : LaurentPolynomial W) * T (-1)) (by
    rw [mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one])

@[simp]
theorem laurent_t : laurent W p (t W p) = T 1 := lift_t _ _ _ _

@[simp]
theorem laurent_u : laurent W p (u W p) = (p : LaurentPolynomial W) * T (-1) := lift_u _ _ _ _

/-- The factor of p accumulated by a negative power of t. -/
theorem laurent_monomial (i : ℤ) :
    laurent W p (monomial W p i) = AddMonoidAlgebra.single i ((p : W) ^ (-i).toNat) := by
  rw [single_eq_C_mul_T, map_pow, map_natCast]
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, i = n ∨ i = -(n : ℤ) := by
    cases i with
    | ofNat n => exact ⟨n, Or.inl rfl⟩
    | negSucc n => exact ⟨n + 1, Or.inr rfl⟩
  · rw [monomial_natCast, map_pow, laurent_t, T_pow]
    simp
  · rw [monomial_neg_natCast, map_pow, laurent_u, mul_pow, T_pow]
    simp

theorem coeff_laurent (z : ReesRing W p) (i : ℤ) :
    (laurent W p z).coeff i = (p : W) ^ (-i).toNat * read W p z i := by
  induction z using monomial_induction W p with
  | term a j =>
    rw [map_smul, laurent_monomial, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single,
      map_smul, read_monomial, Finsupp.smul_single, Finsupp.single_apply, Finsupp.single_apply]
    split
    · subst j; simp [mul_comm]
    · simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, map_add, add_apply,
      hx, hy, mul_add]

/-- Coefficient description of the image, valid even in the presence of p-torsion. -/
theorem mem_range_laurent (f : LaurentPolynomial W) :
    f ∈ (laurent W p).range ↔ ∀ i : ℤ, (p : W) ^ (-i).toNat ∣ f.coeff i := by
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨_, coeff_laurent W p z i⟩
  · intro hf
    choose a ha using hf
    refine ⟨∑ i ∈ f.coeff.support, a i • monomial W p i, ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ f.sum_coeff_single
    apply Finset.sum_congr rfl
    intro i _
    change laurent W p (a i • monomial W p i) = _
    rw [map_smul, laurent_monomial, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm, ← ha]

/-- A torsion-free base is exactly what the Laurent realization requires. -/
theorem laurent_injective_iff : Function.Injective (laurent W p) ↔ IsLeftRegular (p : W) := by
  constructor
  · intro h x y he
    apply smul_monomial_injective W p (-1)
    apply h
    change (p : W) * x = (p : W) * y at he
    rw [map_smul, map_smul, laurent_monomial, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y]
    simpa using congrArg (AddMonoidAlgebra.single (-1 : ℤ)) he
  · intro hp x y h
    apply (normalForm W p).injective
    rw [normalForm_apply, normalForm_apply]
    apply Finsupp.ext
    intro i
    apply hp.pow (-i).toNat
    dsimp only
    rw [← coeff_laurent, ← coeff_laurent, h]

end TauCeti.Prismatic.Gauge
