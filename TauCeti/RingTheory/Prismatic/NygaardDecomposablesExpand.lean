/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDecomposablesTest
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Div

/-!
# Indecomposable grades for polynomial Frobenius substitution

The ring endomorphism X ↦ X^p with ideal (X) has just one nonzero positive
indecomposable grade, in degree p. The calculation uses only positive p and
works over rings with zero divisors.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Polynomial Ideal

variable {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)

local notation "φ" => AlgHom.toRingHom (expand R p)
local notation "J" => span {(X : Polynomial R)}
local notation "F" => fil φ J

include hp in
/-- The first p positive steps coincide. -/
theorem fil_expand_of_le {n : ℕ} (hn : 0 < n) (hle : n ≤ p) : F n = J := by
  ext f
  rw [mem_fil_span_singleton_iff, mem_span_singleton]
  change X ^ n ∣ expand R p f ↔ X ∣ f
  constructor
  · intro h
    rw [← pow_one (X : Polynomial R), X_pow_dvd_iff]
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using (coeff_expand_mul hp f 0).symm.trans
      ((X_pow_dvd_iff.mp h) _ (by simpa using hn))
  · rintro ⟨a, rfl⟩
    rw [map_mul, expand_X]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _

include hp in
/-- Each block of p steps adds one power of X. -/
theorem fil_expand_add (n : ℕ) : F (p + n) = J * F n := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hx : f ∈ J := (fil_expand_of_le (R := R) hp hp le_rfl) ▸
      (show f ∈ F p from fil_antitone (Nat.le_add_right p n) hf)
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    apply Ideal.mul_mem_mul (mem_span_singleton_self _)
    rw [mem_fil_span_singleton_iff] at hf ⊢
    change X ^ (p + n) ∣ expand R p (X * a) at hf
    rwa [map_mul, expand_X, pow_add, (isRegular_X_pow p).left.dvd_cancel_left] at hf
  · have h : J ≤ F p := (fil_expand_of_le hp hp le_rfl).ge
    exact (mul_le_mul_left h _).trans (fil_mul_le _ _)

include hp in
/-- Even the sum of every proper positive product in degree p only sees X². -/
theorem decomposableFil_expand : decomposableFil φ J p = J ^ 2 := by
  have h : F (p + 1) = J ^ 2 := by
    rw [fil_expand_add hp, fil_expand_of_le hp (by decide : 0 < 1) hp, sq]
  refine le_antisymm ((decomposableFil_le_iff _ _ _ _).mpr ⟨h.le, ?_⟩)
    (h ▸ fil_succ_le_decomposableFil φ J p)
  rintro i j hi hj he
  rw [fil_expand_of_le hp hi (by omega), fil_expand_of_le hp hj (by omega), sq]

include hp in
theorem X_notMem_decomposableFil_expand [Nontrivial R] :
    (X : Polynomial R) ∉ decomposableFil φ J p := by
  rw [decomposableFil_expand hp, span_singleton_pow, mem_span_singleton, X_pow_dvd_iff]
  intro h
  simpa using h 1 (by decide)

include hp in
theorem decomposableGr_expand_eq_top_iff [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    decomposableGr φ J n = ⊤ ↔ n ≠ p := by
  rw [decomposableGr_eq_top_iff]
  constructor
  · rintro h rfl
    apply X_notMem_decomposableFil_expand (R := R) hp
    rw [h, fil_expand_of_le hp hp le_rfl]
    exact mem_span_singleton_self _
  · intro h
    refine le_antisymm (decomposableFil_le_fil _ _ _) ?_
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have he : F n = F (n + 1) := by
        rw [fil_expand_of_le hp hn hlt.le, fil_expand_of_le hp (by omega) hlt]
      exact he.le.trans (fil_succ_le_decomposableFil _ _ _)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
      rw [fil_expand_add hp]
      exact (mul_le_mul_left (fil_expand_of_le hp hp le_rfl).ge _).trans
        (fil_mul_le_decomposableFil φ J hp (by omega))

end TauCeti.Prismatic.Nygaard
