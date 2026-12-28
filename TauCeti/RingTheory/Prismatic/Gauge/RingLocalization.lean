/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingLaurent
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The de Rham open of the gauge chart

Localization at the coordinate t gives the Laurent polynomial algebra.
This holds in families with p-torsion as well. The proof controls the
kernel by clearing denominators in the integral normal form.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open LaurentPolynomial

variable (W : Type*) [CommRing W] (p : ℕ)

/-- Every Laurent polynomial can be written over a power of t. -/
theorem exists_laurent_fraction (f : LaurentPolynomial W) :
    ∃ (n : ℕ) (x : ReesRing W p), f * T 1 ^ n = laurent W p x := by
  have h : (laurent W p).comp (Polynomial.aeval (t W p)) = Polynomial.toLaurentAlg := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, laurent_t, Polynomial.toLaurentAlg_apply,
      Polynomial.toLaurent_X]
  obtain ⟨n, g, hg⟩ := f.exists_T_pow
  refine ⟨n, Polynomial.aeval (t W p) g, ?_⟩
  rw [T_pow, mul_one, ← hg, ← Polynomial.toLaurentAlg_apply, ← h, AlgHom.comp_apply]

private theorem clear_monomial (i : ℤ) (a : W) (ha : (p : W) ^ (-i).toNat * a = 0)
    (n : ℕ) (hn : (-i).toNat ≤ n) :
    t W p ^ n * (a • monomial W p i) = 0 := by
  have hc : (n : ℤ).toNat + i.toNat - (n + i).toNat = (-i).toNat := by omega
  rw [mul_smul_comm, ← monomial_natCast W p n, monomial_mul, hc, smul_smul, mul_comm, ha,
    zero_smul]

/-- An explicit common power of t annihilates any element vanishing on this open. -/
theorem clear_laurent_kernel (z : ReesRing W p) (hz : laurent W p z = 0) :
    t W p ^ (read W p z).support.sup (fun i ↦ (-i).toNat) * z = 0 := by
  have h (i : ℤ) : (p : W) ^ (-i).toNat * read W p z i = 0 := by
    rw [← coeff_laurent, hz]
    rfl
  have hs := linearCombination_read W p z
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hs
  conv_lhs => rhs; rw [← hs]
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun i hi ↦ clear_monomial W p i _ (h i) _
    (Finset.le_sup (f := fun j ↦ (-j).toNat) hi)

/-- Localization at t gives the ordinary Laurent polynomial chart. -/
theorem isLocalization_t :
    letI := (laurent W p).toRingHom.toAlgebra
    IsLocalization.Away (t W p) (LaurentPolynomial W) := by
  let _ := (laurent W p).toRingHom.toAlgebra
  apply IsLocalization.Away.mk
  · change IsUnit (laurent W p (t W p))
    rw [laurent_t]
    exact isUnit_T _
  · intro f
    change ∃ (n : ℕ) (x : ReesRing W p), f * laurent W p (t W p) ^ n = laurent W p x
    rw [laurent_t]
    exact exists_laurent_fraction W p f
  · intro a b he
    change laurent W p a = laurent W p b at he
    have hk := clear_laurent_kernel W p (a - b) (by rw [map_sub, he, sub_self])
    rw [mul_sub, sub_eq_zero] at hk
    exact ⟨_, hk⟩

/-- The involution interchanging the two coordinates. -/
def swap : ReesRing W p ≃ₐ[W] ReesRing W p :=
  let s : ReesRing W p →ₐ[W] ReesRing W p := lift p (u W p) (t W p) (u_mul_t W p)
  have h : s.comp s = AlgHom.id W _ := hom_ext (by simp [s]) (by simp [s])
  AlgEquiv.ofAlgHom s s h h

@[simp]
theorem swap_t : swap W p (t W p) = u W p := lift_t _ _ _ _

@[simp]
theorem swap_u : swap W p (u W p) = t W p := lift_u _ _ _ _

@[simp]
theorem swap_swap (x : ReesRing W p) : swap W p (swap W p x) = x :=
  (swap W p).symm_apply_apply x

/-- Laurent coordinate on the Hodge–Tate open. -/
def laurentU : ReesRing W p →ₐ[W] LaurentPolynomial W :=
  (laurent W p).comp (swap W p).toAlgHom

@[simp]
theorem laurentU_u : laurentU W p (u W p) = T 1 := by
  change laurent W p (swap W p _) = _
  rw [swap_u, laurent_t]

@[simp]
theorem laurentU_t : laurentU W p (t W p) = (p : LaurentPolynomial W) * T (-1) := by
  change laurent W p (swap W p _) = _
  rw [swap_t, laurent_u]

/-- The other open is likewise a Laurent polynomial algebra. -/
theorem isLocalization_u :
    letI := (laurentU W p).toRingHom.toAlgebra
    IsLocalization.Away (u W p) (LaurentPolynomial W) := by
  let _ := (laurentU W p).toRingHom.toAlgebra
  apply IsLocalization.Away.mk
  · change IsUnit (laurentU W p (u W p))
    rw [laurentU_u]
    exact isUnit_T _
  · intro f
    obtain ⟨n, x, hx⟩ := exists_laurent_fraction W p f
    refine ⟨n, swap W p x, ?_⟩
    change f * laurentU W p (u W p) ^ n = laurent W p (swap W p (swap W p x))
    rw [laurentU_u, swap_swap, hx]
  · intro a b he
    change laurent W p (swap W p a) = laurent W p (swap W p b) at he
    have hk := clear_laurent_kernel W p (swap W p a - swap W p b)
      (by rw [map_sub, he, sub_self])
    rw [mul_sub, sub_eq_zero] at hk
    have h := congrArg (swap W p) hk
    rw [map_mul, map_mul, map_pow, swap_t, swap_swap, swap_swap] at h
    exact ⟨_, h⟩

end TauCeti.Prismatic.Gauge
