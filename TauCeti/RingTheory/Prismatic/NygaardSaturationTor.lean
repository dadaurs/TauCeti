/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationGraded
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Tor independence of Nygaard quotients

The intersection formula for two ideals is exactly what is needed for
injectivity after tensoring the inclusion with the second quotient. If the
second ideal is projective, this also controls all higher Tor groups.
-/

public section

open CategoryTheory CategoryTheory.Limits Ideal TensorProduct

universe u

namespace TauCeti.Prismatic.Nygaard

variable {B : Type u} [CommRing B] (I K : Ideal B)

local notation "Q" => ModuleCat.of B (B ⧸ I)

/-- The tensor of the inclusion of the step with the coefficient quotient
is injective under the intersection formula. -/
theorem step_rTensor_injective (h : I ⊓ K = I * K) :
    Function.Injective (K.subtype.rTensor (B ⧸ I)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨z, rfl⟩ := (tensorQuotEquivQuotSMul K I).symm.surjective x
  induction z using Submodule.Quotient.induction_on with
  | H y =>
    intro hy
    have hy' := congrArg (TensorProduct.lid B (B ⧸ I)) hy
    rw [tensorQuotEquivQuotSMul_symm_mk, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      map_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one,
      Ideal.Quotient.eq_zero_iff_mem] at hy'
    rw [← (tensorQuotEquivQuotSMul K I).symm.map_zero,
      (tensorQuotEquivQuotSMul K I).symm.injective.eq_iff, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_top_iff, smul_eq_mul, ← h]
    exact ⟨hy', y.property⟩

variable [Module.Projective B I]

/-- All positive Tor groups between these quotients vanish. -/
theorem isZero_Tor_quotient_of_inf_eq_mul (h : I ⊓ K = I * K) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (n + 1)).obj (ModuleCat.of B (B ⧸ K))).obj Q) := by
  cases n with
  | zero =>
    exact K.shortExact_quotientShortComplex.isZero_Tor_one_X₃ _
      (ModuleCat.isZero_Tor_succ_of_flat _ _ _) (step_rTensor_injective I K h)
  | succ n =>
    exact I.shortExact_quotientShortComplex.isZero_Tor_add_two _ _

/-- For any ideal in the first variable, shift by one along its inclusion. -/
theorem isZero_Tor_step (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (n + 1)).obj (ModuleCat.of B K)).obj Q) :=
  K.shortExact_quotientShortComplex.isZero_Tor_X₁ _
    (I.shortExact_quotientShortComplex.isZero_Tor_add_two _ _)
    (ModuleCat.isZero_Tor_succ_of_flat _ _ _)

/-- All positive Tor groups of a subquotient vanish if the smaller ideal
satisfies the intersection formula. -/
theorem isZero_Tor_grade_of_inf_eq_mul (L : Ideal B) (hl : L ≤ K) (h : I ⊓ L = I * L)
    (n : ℕ) : IsZero (((Tor (ModuleCat.{u} B) (n + 1)).obj
      (ModuleCat.of B (K ⧸ Submodule.comap K.subtype L))).obj Q) := by
  cases n with
  | zero =>
    let A := Submodule.comap K.subtype L
    refine A.shortExact_quotientShortComplex.isZero_Tor_one_X₃ _ (isZero_Tor_step I K 0) ?_
    change Function.Injective (A.subtype.rTensor (B ⧸ I))
    let e := Submodule.comapSubtypeEquivOfLe hl
    have he : K.subtype.comp A.subtype = L.subtype.comp e.toLinearMap := rfl
    have h₁ := (step_rTensor_injective I L h).comp (e.rTensor (B ⧸ I)).injective
    change Function.Injective ((L.subtype.rTensor (B ⧸ I)).comp
      (e.toLinearMap.rTensor (B ⧸ I))) at h₁
    rw [← LinearMap.rTensor_comp, ← he, LinearMap.rTensor_comp] at h₁
    exact Function.Injective.of_comp h₁
  | succ n =>
    exact I.shortExact_quotientShortComplex.isZero_Tor_add_two _ _

end TauCeti.Prismatic.Nygaard
