/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebra
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Semilinear coefficient maps of completed monoid algebras

A ring map carrying the defining ideal into the radical of the target
ideal sends decaying coefficients to decaying coefficients. This gives
a semilinear map without requiring equality of the two filtrations.
-/

public noncomputable section

namespace AddMonoidAlgebra

open Filter DirectSum

variable {R S : Type*} [CommRing R] [CommRing S] {M : Type*} [AddMonoid M]
  (I : Ideal R) (J : Ideal S) [IsAdicComplete I R] [IsAdicComplete J S]

local notation "A" => I.extendedIdealCompletion (AddMonoidAlgebra R M)
local notation "B" => J.extendedIdealCompletion (AddMonoidAlgebra S M)

theorem completedCoeff_decay (x : A) (n : ℕ) :
    ∀ᶠ m in cofinite, completedCoeff I m x ∈ I ^ n := by
  have h := adicCoord_decay I (fun _ : M ↦ R) (completedCoefficientEquiv I x) n
  simp_rw [← completedCoeff_apply] at h
  change ∀ᶠ m in cofinite, completedCoeff I m x ∈ I ^ n • (⊤ : Ideal R) at h
  rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h

theorem exists_completedCoeff_eq (v : M → R) (hv : ∀ n : ℕ, ∀ᶠ m in cofinite, v m ∈ I ^ n) :
    ∃ x : A, ∀ m, completedCoeff I m x = v m := by
  obtain ⟨y, hy⟩ := exists_adicCoord_eq I (fun _ : M ↦ R) v (fun n ↦ by
    change ∀ᶠ m in cofinite, v m ∈ I ^ n • (⊤ : Ideal R)
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact hv n)
  refine ⟨(completedCoefficientEquiv I).symm y, fun m ↦ ?_⟩
  rw [completedCoeff_apply, LinearEquiv.apply_symm_apply, hy]

variable (σ : R →+* S) (hI : I.FG) (hσ : I ≤ J.radical.comap σ)

include hI hσ in
theorem exists_completedCoeff_map (x : A) :
    ∃ y : B, ∀ m, completedCoeff J m y = σ (completedCoeff I m x) := by
  apply exists_completedCoeff_eq
  rw [Ideal.comap_radical] at hσ
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hσ hI
  intro n
  filter_upwards [completedCoeff_decay I x (k * n)] with m hm
  have h := Ideal.mem_map_of_mem σ hm
  rw [pow_mul, Ideal.map_pow] at h
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hk) n h

/-- Change coefficients while retaining the exponent group. -/
def completedMapCoefficients : A →ₛₗ[σ] B where
  toFun x := (exists_completedCoeff_map I J σ hI hσ x).choose
  map_add' x y := by
    apply completedCoeff_ext J
    intro m
    rw [map_add, (exists_completedCoeff_map I J σ hI hσ (x + y)).choose_spec,
      (exists_completedCoeff_map I J σ hI hσ x).choose_spec,
      (exists_completedCoeff_map I J σ hI hσ y).choose_spec, map_add, map_add]
  map_smul' r x := by
    apply completedCoeff_ext J
    intro m
    rw [map_smul, (exists_completedCoeff_map I J σ hI hσ (r • x)).choose_spec,
      (exists_completedCoeff_map I J σ hI hσ x).choose_spec, map_smul, smul_eq_mul,
      smul_eq_mul, map_mul]

theorem completedCoeff_mapCoefficients (x : A) (m : M) :
    completedCoeff J m (completedMapCoefficients I J σ hI hσ x) = σ (completedCoeff I m x) :=
  (exists_completedCoeff_map I J σ hI hσ x).choose_spec m

theorem bijective_completedMapCoefficients (e : R ≃+* S)
    (he : I ≤ J.radical.comap e.toRingHom) (hJ : J.FG)
    (hi : J ≤ I.radical.comap e.symm.toRingHom) :
    Function.Bijective (completedMapCoefficients (M := M) I J e.toRingHom hI he) := by
  constructor
  · intro x y h
    refine completedCoeff_ext I fun m ↦ e.injective ?_
    change e.toRingHom _ = e.toRingHom _
    rw [← completedCoeff_mapCoefficients I J _ hI he, ← completedCoeff_mapCoefficients I J _ hI he,
      h]
  · intro y
    refine ⟨completedMapCoefficients J I e.symm.toRingHom hJ hi y, completedCoeff_ext J fun m ↦ ?_⟩
    rw [completedCoeff_mapCoefficients, completedCoeff_mapCoefficients]
    exact e.apply_symm_apply _

end AddMonoidAlgebra
