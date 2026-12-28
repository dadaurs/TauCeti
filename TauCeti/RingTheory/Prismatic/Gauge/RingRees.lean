/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingLaurent
public import TauCeti.RingTheory.Prismatic.Gauge.RingGrading
public import TauCeti.RingTheory.Prismatic.Gauge.RingSpecialization

/-!
# Identification with the extended Rees algebra

The subalgebra of Laurent polynomials with prescribed coefficients
in negative degrees has the two-coordinate presentation precisely
when p acts injectively. On the degree `-i` line, the two sections
record the inclusion of the filtration and the division by p respectively.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open LaurentPolynomial

variable (W : Type*) [CommRing W] (p : ℕ)

/-- The extended Rees algebra of the p-adic filtration, as a subalgebra
of Laurent polynomials. -/
def pAdicRees : Subalgebra W (LaurentPolynomial W) :=
  (laurent W p).range.copy {f | ∀ i : ℤ, (p : W) ^ (-i).toNat ∣ f.coeff i}
    (Set.ext fun f ↦ (mem_range_laurent W p f).symm)

theorem mem_pAdicRees (f : LaurentPolynomial W) :
    f ∈ pAdicRees W p ↔ ∀ i : ℤ, (p : W) ^ (-i).toNat ∣ f.coeff i := by rfl

theorem pAdicRees_eq_range : pAdicRees W p = (laurent W p).range := by
  ext f
  exact (mem_pAdicRees W p f).trans (mem_range_laurent W p f).symm

/-- The Laurent polynomial presentation of the Rees ring over a base with regular p. -/
def reesEquiv (hp : IsLeftRegular (p : W)) :
    ReesRing W p ≃ₐ[W] pAdicRees W p :=
  AlgEquiv.ofBijective ((laurent W p).codRestrict (pAdicRees W p)
    (fun z ↦ by rw [pAdicRees_eq_range]; exact ⟨z, rfl⟩)) (by
      refine ⟨fun x y h ↦ (laurent_injective_iff W p).mpr hp (congrArg Subtype.val h), ?_⟩
      intro f
      obtain ⟨x, hx⟩ := (mem_range_laurent W p f).mpr ((mem_pAdicRees W p f).mp f.property)
      exact ⟨x, Subtype.ext hx⟩)

theorem reesEquiv_apply (hp : IsLeftRegular (p : W)) (x : ReesRing W p) :
    (reesEquiv W p hp x : LaurentPolynomial W) = laurent W p x := by rfl

/-- The degree `-i` line maps to `p ^ max(i,0) W t^(-i)`. -/
theorem reesEquiv_piece (hp : IsLeftRegular (p : W)) (i : ℤ) (a : W) :
    (reesEquiv W p hp (pieceEquiv W p (-i) a) : LaurentPolynomial W) =
      AddMonoidAlgebra.single (-i) ((p : W) ^ i.toNat * a) := by
  rw [reesEquiv_apply, pieceEquiv_apply, map_smul, laurent_monomial,
    AddMonoidAlgebra.smul_single, smul_eq_mul, neg_neg, mul_comm]

theorem monomial_neg (i : ℤ) :
    monomial W p (-i) = t W p ^ (-i).toNat * u W p ^ i.toNat := by
  have hm := monomial_mul W p ((-i).toNat : ℤ) (-i.toNat : ℤ)
  have he : ((-i).toNat : ℤ) + (-i.toNat : ℤ) = -i := by omega
  rw [monomial_natCast, monomial_neg_natCast, he, show ((-i).toNat : ℤ).toNat +
    (-i.toNat : ℤ).toNat - (-i).toNat = 0 by omega, pow_zero, one_smul] at hm
  exact hm.symm

theorem atT_piece (i : ℤ) (a : W) :
    atT W p (pieceEquiv W p (-i) a) = (p : W) ^ i.toNat * a := by
  rw [pieceEquiv_apply, map_smul, smul_eq_mul, mul_comm]
  rw [monomial_neg, map_mul, map_pow, map_pow, atT_t, atT_u, one_pow, one_mul]

theorem atU_piece (i : ℤ) (a : W) :
    atU W p (pieceEquiv W p (-i) a) = (p : W) ^ (-i).toNat * a := by
  rw [pieceEquiv_apply, map_smul, smul_eq_mul, mul_comm]
  rw [monomial_neg, map_mul, map_pow, map_pow, atU_t, atU_u, one_pow, mul_one]

end TauCeti.Prismatic.Gauge
