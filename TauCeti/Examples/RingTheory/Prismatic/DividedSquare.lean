/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.Prismatic.DividedRootNygaard
public import TauCeti.RingTheory.Prismatic.QDividedFactorial
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion

/-!
# The first divided square in a truncated crystalline model

Over the 2-adic integers the algebra with relations `Y² = 0` and `X² = 2Y`
admits a Frobenius lift sending `X` to its square and killing `Y`.
The normalized generator `Y` therefore has a different Frobenius behavior
from the ordinary coordinate `X`.
-/

public noncomputable section

namespace TauCeti.Prismatic.QuadModel

open QuadraticAlgebra Ideal Nygaard QCrys DeltaRing

/-- The coefficient ring. -/
abbrev R := ℤ_[2]

/-- Dual numbers over the coefficient ring. -/
abbrev B := QuadraticAlgebra R 0 0

/-- Adjoin a square root of twice the nilpotent element. -/
abbrev D := QuadraticAlgebra B (2 * omega) 0

/-- The ordinary coordinate. -/
@[expose] def X : D := omega

/-- The divided square. -/
@[expose] def Y : D := algebraMap B D omega

/-- The defining relation of the ordinary coordinate. -/
theorem X_sq : X ^ 2 = 2 * Y := by
  ext <;> simp [X, Y, pow_two]

/-- The divided square is square-zero. -/
@[simp] theorem Y_sq : Y ^ 2 = 0 := by
  ext <;> simp [Y, pow_two]

/-- Substitution of the divided square times two for the ordinary coordinate. -/
def F : D →+* D where
  toFun z := ⟨⟨z.re.re, 2 * z.im.re⟩, 0⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp [mul_add]
  map_mul' z w := by
    ext : 2 <;> simp
    ring

/-- Coordinate formula for the lifted endomorphism. -/
theorem F_apply (z : D) : F z = ⟨⟨z.re.re, 2 * z.im.re⟩, 0⟩ := by rfl

/-- The ordinary coordinate maps to its square. -/
theorem F_X : F X = X ^ 2 := by
  rw [X_sq, F_apply]
  ext <;> simp [X, Y]

/-- Frobenius kills the divided square. -/
@[simp] theorem F_Y : F Y = 0 := by
  rw [F_apply]
  ext <;> simp [Y]

/-- The coordinate formula lifts absolute Frobenius modulo two. -/
theorem isFrobeniusLift_F : DeltaRing.IsFrobeniusLift 2 F := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := (isFrobeniusLift_id_padicInt (p := 2)).dvd_sub_pow z.re.re
  change z.re.re - z.re.re ^ 2 = 2 * a at ha
  refine ⟨⟨⟨a, z.im.re - z.re.re * z.re.im - z.im.re ^ 2⟩, -(z.re * z.im)⟩, ?_⟩
  rw [F_apply]
  rw [pow_two] at ha ⊢
  ext : 2 <;>
    simp only [mk_zero_eq_C, C_eq_algebraMap, re_sub, algebraMap_re, im_sub, algebraMap_im,
      zero_sub, re_neg, im_neg, Nat.cast_ofNat, re_mul, im_mul, re_ofNat, im_ofNat,
      re_add, im_add, re_omega, im_omega, mul_zero, mul_neg, zero_mul, neg_zero,
      add_zero, zero_add, neg_inj, mul_one] <;>
    first | exact ha | ring

private theorem two_regular_quad {A : Type*} [CommRing A] {a b : A}
    (h : IsRegular (2 : A)) : IsRegular (2 : QuadraticAlgebra A a b) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y he
  change 2 * x = 2 * y at he
  ext
  · apply h.left
    simpa [two_mul] using congrArg QuadraticAlgebra.re he
  · apply h.left
    simpa [two_mul] using congrArg QuadraticAlgebra.im he

private theorem complete_quad {A : Type*} [CommRing A] {a b : A}
    (h : IsAdicComplete (span {(2 : A)}) A) :
    IsAdicComplete (span {(2 : QuadraticAlgebra A a b)}) (QuadraticAlgebra A a b) := by
  have he := IsAdicComplete.of_finite_projective (span {(2 : A)}) (QuadraticAlgebra A a b)
  rw [← IsAdicComplete.map_algebraMap_iff (S := QuadraticAlgebra A a b), Ideal.map_span,
    Set.image_singleton, map_ofNat] at he
  exact he

/-- Multiplication by two is injective on this algebra. -/
theorem two_regular : IsRegular (2 : D) :=
  two_regular_quad (two_regular_quad (isRegular_iff_ne_zero.mpr (by norm_num : (2 : R) ≠ 0)))

/-- The algebra is already complete because both extensions are finite free. -/
theorem two_complete : IsAdicComplete (span {(2 : D)}) D := by
  refine complete_quad (complete_quad ?_)
  have h : (2 : R) = ((2 : ℕ) : R) := by norm_num
  rw [h, ← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

/-- The divided square is nonzero modulo two. -/
theorem not_two_dvd_Y : ¬(2 : D) ∣ Y := by
  rintro ⟨x, hx⟩
  have h : (1 : R) = 2 * x.re.im := by
    have e := congrArg (fun z : D ↦ z.re.im) hx
    change (1 : R) = (2 * x).re.im at e
    simpa only [two_mul, re_add, im_add] using e
  have h0 := congrArg (PadicInt.toZMod (p := 2)) h
  rw [map_one, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul] at h0
  exact one_ne_zero h0

/-- The δ-structure induced by the explicit endomorphism. -/
@[instance_reducible] def deltaStructure : DeltaRing 2 D :=
  ofFrobeniusLift (by simpa using two_regular) F isFrobeniusLift_F

attribute [local instance] deltaStructure

/-- Frobenius is the chosen substitution map. -/
theorem frobenius_eq : DeltaRing.frobenius 2 D = F :=
  frobenius_ofFrobeniusLift _ _ _

/-- The variable has rank one. -/
theorem delta_X : delta 2 X = 0 := by
  apply delta_eq_zero_of_frobenius_eq_pow (by simpa using two_regular.left)
  rw [frobenius_eq, F_X]

local notation "J" => span {(2 : D)}

/-- The variable represents a degree-one Nygaard class. -/
theorem X_mem_fil_one : X ∈ fil F J 1 := by
  rw [mem_fil_span_singleton_iff, pow_one, F_X, X_sq]
  exact dvd_mul_right _ _

/-- The divided square belongs to every Nygaard ideal in this model. -/
theorem Y_mem_fil (n : ℕ) : Y ∈ fil F J n := by
  rw [mem_fil_iff, F_Y]
  exact zero_mem _

/-- The q-divided power at q = 1 recovers the second variable. -/
theorem gamma_X : gamma 2 1 X = Y := by
  apply gamma_eq_of_mul_eq (by simpa [qInteger_one_left] using two_regular)
  rw [qInteger_one_left, delta_X, add_zero, frobenius_eq, F_X, X_sq]
  norm_num

/-- The degree-one divided Frobenius recovers the divided square integrally. -/
theorem dividedFrobenius_X :
    dividedFrobenius F two_regular 1 ⟨X, X_mem_fil_one⟩ = Y := by
  rw [dividedFrobenius_eq_iff, pow_one]
  exact (F_X.trans X_sq).symm

/-- The class of X in the actual quotient of the first two steps. -/
def symbolX : gr F J 1 :=
  Submodule.Quotient.mk (⟨X, X_mem_fil_one⟩ : fil F J 1)

/-- The degree-one symbol maps to the class of Y in the reduction. -/
theorem grDividedFrobenius_X :
    grDividedFrobenius F two_regular 1 symbolX = Ideal.Quotient.mk J Y := by
  rw [symbolX, grDividedFrobenius_mk, dividedFrobenius_X]
  rfl

/-- The computed symbol is nonzero. -/
theorem symbolX_ne_zero : symbolX ≠ 0 := by
  intro h
  have he := grDividedFrobenius_X
  rw [h, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at he
  exact not_two_dvd_Y he

/-- In particular the variable does not belong to the next step. -/
theorem X_notMem_fil_two : X ∉ fil F J 2 := by
  intro h
  apply symbolX_ne_zero
  rw [symbolX, Submodule.Quotient.mk_eq_zero]
  exact h

end TauCeti.Prismatic.QuadModel
