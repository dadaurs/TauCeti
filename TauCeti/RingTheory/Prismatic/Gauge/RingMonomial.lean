/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Ring

/-!
# Normal monomials in the gauge chart

The normal monomials are indexed by integers. Their product collects
one factor of p for each cancellation of two opposite coordinates.
In particular they span the chart, even over rings with p-torsion.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

variable (W : Type*) [CommRing W] (p : ℕ)

/-- The monomial of degree `i` left after all factors of `tu` have been removed. -/
def monomial (i : ℤ) : ReesRing W p :=
  t W p ^ i.toNat * u W p ^ (-i).toNat

@[simp]
theorem monomial_natCast (n : ℕ) : monomial W p n = t W p ^ n := by
  simp [monomial]

@[simp]
theorem monomial_neg_natCast (n : ℕ) : monomial W p (-n) = u W p ^ n := by
  simp [monomial]

@[simp]
theorem monomial_zero : monomial W p 0 = 1 := by
  simp [monomial]

@[simp]
theorem monomial_one : monomial W p 1 = t W p := by
  simp [monomial]

@[simp]
theorem monomial_neg_one : monomial W p (-1) = u W p := by
  simp [monomial]

/-- Multiplication of normal monomials, including the power of the scalar p. -/
theorem monomial_mul (i j : ℤ) :
    monomial W p i * monomial W p j =
      (p : W) ^ (i.toNat + j.toNat - (i + j).toNat) • monomial W p (i + j) := by
  let e := i.toNat + j.toNat - (i + j).toNat
  have h₁ : i.toNat + j.toNat = e + (i + j).toNat := by omega
  have h₂ : (-i).toNat + (-j).toNat = e + (-(i + j)).toNat := by omega
  conv_lhs =>
    rw [monomial, monomial, mul_mul_mul_comm, ← pow_add, ← pow_add, h₁, h₂, pow_add,
      pow_add, mul_mul_mul_comm, ← mul_pow, t_mul_u]
  exact (congrArg (fun x : ReesRing W p ↦ x * monomial W p (i + j))
    (show (p : ReesRing W p) ^ e = algebraMap W _ ((p : W) ^ e) by
      rw [map_pow, map_natCast])).trans (Algebra.smul_def _ _).symm

/-- Induction on the generators and algebra operations of the gauge chart. -/
@[elab_as_elim]
theorem rees_induction {P : ReesRing W p → Prop} (z : ReesRing W p)
    (constant : ∀ a, P (algebraMap W _ a))
    (add : ∀ a b, P a → P b → P (a + b))
    (mul_t : ∀ a, P a → P (a * t W p))
    (mul_u : ∀ a, P a → P (a * u W p)) : P z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction a using MvPolynomial.induction_on with
  | C a => exact constant a
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | mul_X a i ha =>
    rw [map_mul]
    cases i
    · rw [mk_X_false]; exact mul_t _ ha
    · rw [mk_X_true]; exact mul_u _ ha

/-- Every element is a sum of scalar multiples of normal monomials. -/
@[elab_as_elim]
theorem monomial_induction {P : ReesRing W p → Prop} (z : ReesRing W p)
    (term : ∀ (a : W) (i : ℤ), P (a • monomial W p i))
    (add : ∀ a b, P a → P b → P (a + b)) : P z := by
  have H : ∀ (b : W) i, P (b • (z * monomial W p i)) := by
    induction z using rees_induction W p with
    | constant a =>
      intro b i
      rw [← Algebra.smul_def, smul_smul]
      exact term _ i
    | add a b ha hb =>
      intro c i
      rw [add_mul, smul_add]
      exact add _ _ (ha c i) (hb c i)
    | mul_t a ha =>
      intro c i
      rw [mul_assoc, ← monomial_one W p, monomial_mul, mul_smul_comm, smul_smul]
      exact ha _ _
    | mul_u a ha =>
      intro c i
      rw [mul_assoc, ← monomial_neg_one W p, monomial_mul, mul_smul_comm, smul_smul]
      exact ha _ _
  simpa using H 1 0

theorem span_monomial : Submodule.span W (Set.range (monomial W p)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  induction z using monomial_induction W p with
  | term a i =>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  | add x y hx hy => exact Submodule.add_mem _ hx hy

end TauCeti.Prismatic.Gauge
