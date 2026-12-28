/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingCoaction
public import TauCeti.RingTheory.Prismatic.Gauge.RingScale

/-!
# Weight spaces on points of the gauge chart

The universal Laurent coaction evaluates at a unit to the change of
trivialization. Testing at all algebras thus detects the integer grading.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open LaurentPolynomial

universe w

variable {W : Type w} [CommRing W] {p : ℕ}
variable {A : Type*} [CommRing A] [Algebra W A]

/-- Evaluation of the coaction is the rescaling action on points. -/
theorem eval₂_coact (x : ReesRing W p →ₐ[W] A) (a : Aˣ) (z : ReesRing W p) :
    eval₂ x.toRingHom a (coact W p z) = rescale a x z := by
  let f : LaurentPolynomial (ReesRing W p) →ₐ[W] A := {
    toRingHom := eval₂ x.toRingHom a
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply W (ReesRing W p), ← C_eq_algebraMap]
      exact (eval₂_C x.toRingHom a _).trans (x.commutes c) }
  have he : f.comp (coact W p) = rescale a x := by
    apply hom_ext
    · rw [AlgHom.comp_apply, coact_t, rescale_t]
      change eval₂ x.toRingHom a _ = _
      rw [eval₂_C_mul_T, zpow_one, mul_comm]
      rfl
    · rw [AlgHom.comp_apply, coact_u, rescale_u]
      change eval₂ x.toRingHom a _ = _
      rw [eval₂_C_mul_T, zpow_neg_one, mul_comm]
      rfl
  exact AlgHom.congr_fun he z

theorem coact_counit (z : ReesRing W p) :
    eval₂ (RingHom.id _) 1 (coact W p z) = z := by
  exact (eval₂_coact (AlgHom.id W _) 1 z).trans
    (AlgHom.congr_fun (rescale_one (AlgHom.id W _)) z)

theorem rescale_of_mem_piece (x : ReesRing W p →ₐ[W] A) (a : Aˣ)
    {i : ℤ} {z : ReesRing W p} (h : z ∈ piece W p i) :
    rescale a x z = x z * (a ^ i).val := by
  rw [← eval₂_coact, (mem_piece_iff_coact _ _ _ _).mp h, eval₂_C_mul_T]
  rfl

/-- The tautological invertible Laurent variable. -/
def parameter (R : Type*) [CommRing R] : (LaurentPolynomial R)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩

@[simp]
theorem parameter_zpow (R : Type*) [CommRing R] (i : ℤ) :
    ((parameter R) ^ i).val = T i := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, i = n ∨ i = -(n : ℤ) := by
    cases i with
    | ofNat n => exact ⟨n, Or.inl rfl⟩
    | negSucc n => exact ⟨n + 1, Or.inr rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    change T 1 ^ n = _
    rw [T_pow, mul_one]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change T (-1) ^ n = _
    rw [T_pow, mul_neg_one]

theorem coact_eq_rescale :
    coact W p = rescale (parameter _) (IsScalarTower.toAlgHom W (ReesRing W p)
      (LaurentPolynomial (ReesRing W p))) := by
  apply hom_ext
  · rw [coact_t, rescale_t]
    exact mul_comm (C (t W p)) (T 1)
  · rw [coact_u, rescale_u]
    exact mul_comm (C (u W p)) (T (-1))

/-- A function has weight i exactly when it is homogeneous of degree i. -/
theorem mem_piece_iff_rescale (z : ReesRing W p) (i : ℤ) :
    z ∈ piece W p i ↔ ∀ (B : Type w) [CommRing B] [Algebra W B]
      (x : ReesRing W p →ₐ[W] B) (a : Bˣ), rescale a x z = x z * (a ^ i).val := by
  refine ⟨fun h _ _ _ x a ↦ rescale_of_mem_piece x a h, ?_⟩
  intro h
  rw [mem_piece_iff_coact, coact_eq_rescale, h, parameter_zpow]
  rfl

end TauCeti.Prismatic.Gauge
