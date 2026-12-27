/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Prismatic.NygaardGoodDescent

/-!
# Descent of membership in the image of graded divided Frobenius

The image in degree n is detected by one congruence modulo the
(n+1)-st power of the generator. To descend this congruence, take
the module quotient by the sum of the image of the coefficient
homomorphism and the principal ideal. Faithful flatness detects
vanishing in the quotient, with tensor products taken along Frobenius.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal TensorProduct

variable {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
  {φ : A →+* A} {ψ : B →+* B} {d : A} (hd : IsRegular d)

/-- An elementary congruence characterizing the image, without a choice
of preimage of the generator under Frobenius. -/
theorem mk_mem_range_grDividedFrobenius_iff (φ : A →+* A) (n : ℕ) (y : A) :
    Ideal.Quotient.mk (span {d}) y ∈ Set.range (grDividedFrobenius φ hd n) ↔
      ∃ x z, φ x + d ^ (n + 1) * z = d ^ n * y := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [grDividedFrobenius_mk] at hv
    obtain ⟨z, hz⟩ := mem_span_singleton.mp (Ideal.Quotient.eq.mp hv.symm)
    refine ⟨x, z, ?_⟩
    rw [← pow_mul_dividedFrobenius hd x, pow_succ, mul_assoc, ← hz, ← mul_add,
      add_sub_cancel]
  · rintro ⟨x, z, hz⟩
    have he : d ^ n * (y - d * z) = φ x := by
      rw [mul_sub, ← mul_assoc, ← pow_succ, ← hz, add_sub_cancel_right]
    have hx : x ∈ fil φ (span {d}) n := by
      rw [mem_fil_iff, span_singleton_pow, mem_span_singleton]
      exact ⟨_, he.symm⟩
    refine ⟨Submodule.Quotient.mk (⟨x, hx⟩ : fil φ (span {d}) n), ?_⟩
    rw [grDividedFrobenius_mk, (dividedFrobenius_eq_iff hd).mpr he]
    symm
    exact Ideal.Quotient.eq.mpr (mem_span_singleton.mpr ⟨z, sub_sub_cancel _ _⟩)

variable [Algebra A B] [Module.FaithfullyFlat A B]

private theorem exists_add_mul_of_tensor [Algebra A T] (w y : T) (b : B) (z : B ⊗[A] T)
    (hz : b ⊗ₜ[A] (1 : T) + (1 ⊗ₜ[A] w) * z = 1 ⊗ₜ[A] y) :
    ∃ x : A, ∃ v : T, algebraMap A T x + w * v = y := by
  let M := LinearMap.range (Algebra.linearMap A T) ⊔ (span {w}).restrictScalars A
  let q := M.mkQ
  have h₁ : q 1 = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left ⟨1, map_one (algebraMap A T)⟩
  have hw (t : T) : q (w * t) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (show w * t ∈ span {w} from mem_span_singleton.mpr
      (dvd_mul_right _ _))
  have hmul (u : B ⊗[A] T) : q.baseChange B ((1 ⊗ₜ[A] w) * u) = 0 := by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [mul_add, map_add, hu, hv, add_zero]
    | tmul a t =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, hw, tmul_zero]
  have he := congrArg (q.baseChange B) hz
  rw [map_add, hmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h₁, tmul_zero,
    add_zero] at he
  have hy : q y = 0 := Module.FaithfullyFlat.tensorProduct_mk_injective (B := B) (T ⧸ M)
    (by rw [map_zero]; exact he.symm)
  obtain ⟨_, ⟨x, rfl⟩, t, ht, hh⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero M).mp hy)
  obtain ⟨v, rfl⟩ := mem_span_singleton.mp (show t ∈ span {w} from ht)
  exact ⟨x, v, hh⟩

private theorem exists_add_mul_of_equiv [Algebra A T] (f : T →+* B)
    (ψ : B →+* B) (e : B ⊗[A] T ≃+* B) (he : ∀ b t, e (b ⊗ₜ[A] t) = ψ b * f t)
    (w y : T) (b z : B) (hz : ψ b + f w * z = f y) :
    ∃ x : A, ∃ v : T, algebraMap A T x + w * v = y := by
  apply exists_add_mul_of_tensor w y b (e.symm z)
  apply e.injective
  rw [map_add, map_mul, he, he, he, RingEquiv.apply_symm_apply, map_one, map_one,
    one_mul, one_mul, mul_one, hz]

local notation "ι" => algebraMap A B

variable (h : IsFrobeniusPushout φ ψ)
include h

/-- Solvability of a Frobenius congruence descends along a faithfully
flat relative Frobenius isomorphism. -/
theorem exists_frobenius_add_mul_iff (w y : A) :
    (∃ b z, ψ b + ι w * z = ι y) ↔ ∃ a t, φ a + w * t = y := by
  constructor
  · rintro ⟨b, z, hz⟩
    obtain ⟨e, he⟩ := h
    exact @exists_add_mul_of_equiv A B A _ _ _ _ _ φ.toAlgebra ι ψ e he w y b z hz
  · rintro ⟨a, t, rfl⟩
    refine ⟨ι a, ι t, ?_⟩
    rw [map_add, map_mul, ← RingHom.comp_apply, ← h.commutes, RingHom.comp_apply]

/-- A class comes from the graded divided Frobenius exactly when its
base change does, in every degree. -/
theorem mk_mem_range_grDividedFrobenius_map_iff (he : IsRegular (ι d)) (n : ℕ) (y : A) :
    Ideal.Quotient.mk (span {ι d}) (ι y) ∈ Set.range (grDividedFrobenius ψ he n) ↔
      Ideal.Quotient.mk (span {d}) y ∈ Set.range (grDividedFrobenius φ hd n) := by
  rw [mk_mem_range_grDividedFrobenius_iff, mk_mem_range_grDividedFrobenius_iff]
  simpa only [map_pow, map_mul] using exists_frobenius_add_mul_iff h (d ^ (n + 1)) (d ^ n * y)

/-- The inverse image of the comparison range along the reduction
map of a faithfully flat Frobenius pushout is the original range. -/
theorem preimage_range_grDividedFrobenius (he : IsRegular (ι d))
    (hJ : (span {d}).map ι ≤ span {ι d}) (n : ℕ) :
    (Ideal.quotientMap (span {ι d}) ι (map_le_iff_le_comap.mp hJ)) ⁻¹'
      Set.range (grDividedFrobenius ψ he n) = Set.range (grDividedFrobenius φ hd n) := by
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Set.mem_preimage, Ideal.quotientMap_mk]
  exact mk_mem_range_grDividedFrobenius_map_iff hd h he n y

end TauCeti.Prismatic.Nygaard
