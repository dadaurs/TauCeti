/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Examples.RingTheory.Prismatic.DividedSquare

/-!
# Full Nygaard calculation for the divided square

In the 2-adic algebra with `X² = 2Y` and `Y² = 0`, the degree-zero image
consists of constants modulo two. In every positive degree the image
is the full dual numbers modulo two. The formulas below give representatives
in the filtered ring and compute the comparison on their classes.
-/

public noncomputable section

namespace TauCeti.Prismatic.QuadModel

open QuadraticAlgebra Ideal Nygaard

local notation "J" => span {(2 : D)}
local notation "π" => Ideal.Quotient.mk J

private theorem two_pow_mul_re {A : Type*} [CommRing A] {a b : A} (n : ℕ)
    (z : QuadraticAlgebra A a b) :
    ((2 : QuadraticAlgebra A a b) ^ n * z).re = 2 ^ n * z.re := by
  have he : (2 : QuadraticAlgebra A a b) ^ n = algebraMap A _ (2 ^ n) := by
    rw [map_pow, map_ofNat]
  rw [he, re_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero]

private theorem two_pow_mul_im {A : Type*} [CommRing A] {a b : A} (n : ℕ)
    (z : QuadraticAlgebra A a b) :
    ((2 : QuadraticAlgebra A a b) ^ n * z).im = 2 ^ n * z.im := by
  have he : (2 : QuadraticAlgebra A a b) ^ n = algebraMap A _ (2 ^ n) := by
    rw [map_pow, map_ofNat]
  rw [he, im_mul, algebraMap_re, algebraMap_im]
  ring

/-- Coordinate test for the integral divided Frobenius. -/
theorem F_eq_two_pow_mul_iff (n : ℕ) (z : D) (b : B) :
    F z = 2 ^ n * algebraMap B D b ↔
      z.re.re = 2 ^ n * b.re ∧ 2 * z.im.re = 2 ^ n * b.im := by
  rw [F_apply, QuadraticAlgebra.ext_iff, two_pow_mul_re, two_pow_mul_im, algebraMap_re,
    algebraMap_im, mul_zero, QuadraticAlgebra.ext_iff, two_pow_mul_re, two_pow_mul_im]
  simp

/-- Membership in a Nygaard step imposes only two coefficient conditions. -/
theorem mem_fil_iff_dvd (n : ℕ) (z : D) :
    z ∈ fil F J n ↔ (2 : R) ^ n ∣ z.re.re ∧ (2 : R) ^ n ∣ 2 * z.im.re := by
  rw [mem_fil_span_singleton_iff]
  constructor
  · rintro ⟨w, h⟩
    rw [F_apply] at h
    have he := congrArg QuadraticAlgebra.re h
    rw [two_pow_mul_re, QuadraticAlgebra.ext_iff, two_pow_mul_re, two_pow_mul_im] at he
    exact ⟨⟨_, he.1⟩, ⟨_, he.2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨algebraMap B D ⟨a, b⟩, (F_eq_two_pow_mul_iff _ _ _).mpr ⟨ha, hb⟩⟩

/-- The ordinary coordinate gains one degree relative to the constant term. -/
theorem mem_fil_succ_iff (n : ℕ) (z : D) :
    z ∈ fil F J (n + 1) ↔ (2 : R) ^ (n + 1) ∣ z.re.re ∧ (2 : R) ^ n ∣ z.im.re := by
  have h : IsRegular (2 : R) := isRegular_iff_ne_zero.mpr (by norm_num)
  rw [mem_fil_iff_dvd, pow_succ', h.left.dvd_cancel_left]

/-- An integral representative of any prescribed linear polynomial in Y
under divided Frobenius of degree n + 1. -/
def representative (n : ℕ) (b : B) : D :=
  ⟨⟨2 ^ (n + 1) * b.re, 0⟩, ⟨2 ^ n * b.im, 0⟩⟩

theorem F_representative (n : ℕ) (b : B) :
    F (representative n b) = 2 ^ (n + 1) * algebraMap B D b := by
  rw [F_eq_two_pow_mul_iff]
  exact ⟨rfl, by simp only [representative, pow_succ', mul_assoc]⟩

theorem representative_mem (n : ℕ) (b : B) : representative n b ∈ fil F J (n + 1) :=
  mem_fil_span_singleton_iff.mpr ⟨_, F_representative n b⟩

/-- The divided Frobenius takes this representative to the prescribed element. -/
theorem dividedFrobenius_representative (n : ℕ) (b : B) :
    dividedFrobenius F two_regular (n + 1) ⟨representative n b, representative_mem n b⟩ =
      algebraMap B D b := by
  rw [dividedFrobenius_eq_iff]
  exact (F_representative n b).symm


/-- Every divided Frobenius value belongs to the dual-number subalgebra. -/
theorem exists_dividedFrobenius_eq (n : ℕ) (z : fil F J n) :
    ∃ b : B, dividedFrobenius F two_regular n z = algebraMap B D b := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_fil_iff_dvd n z.val).mp z.property
  refine ⟨⟨a, b⟩, ?_⟩
  rw [dividedFrobenius_eq_iff, eq_comm, F_eq_two_pow_mul_iff]
  exact ⟨ha, hb⟩

/-- Every positive graded piece maps onto the dual-number image in the reduction. -/
theorem range_grDividedFrobenius_succ (n : ℕ) :
    Set.range (grDividedFrobenius F two_regular (n + 1)) =
      Set.range ((π).comp (algebraMap B D)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨b, hb⟩ := exists_dividedFrobenius_eq (n + 1) z
      refine ⟨b, ?_⟩
      rw [grDividedFrobenius_mk, hb]
      rfl
  · rintro ⟨b, rfl⟩
    let z : fil F J (n + 1) := ⟨representative n b, representative_mem n b⟩
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [grDividedFrobenius_mk]
    exact congrArg π (dividedFrobenius_representative n b)

/-- In degree zero the image consists only of constants. -/
theorem range_grDividedFrobenius_zero :
    Set.range (grDividedFrobenius F two_regular 0) =
      Set.range (((π).comp (algebraMap B D)).comp (algebraMap R B)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      refine ⟨z.val.re.re, ?_⟩
      rw [grDividedFrobenius_mk, dividedFrobenius_zero_apply]
      change π (algebraMap B D (algebraMap R B z.val.re.re)) = π (F z.val)
      symm
      rw [Ideal.Quotient.eq, mem_span_singleton]
      refine ⟨algebraMap B D ⟨0, z.val.im.re⟩, ?_⟩
      rw [F_apply]
      ext : 2 <;> simp
  · rintro ⟨a, rfl⟩
    let z : fil F J 0 := ⟨algebraMap B D (algebraMap R B a), by simp⟩
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [grDividedFrobenius_mk, dividedFrobenius_zero_apply]
    change π (F z.val) = π (algebraMap B D (algebraMap R B a))
    apply congrArg π
    rw [F_apply]
    ext : 2 <;> simp [z]

private theorem two_dvd_algebraMap_iff {A : Type*} [CommRing A] {a b : A} (z : A) :
    (2 : QuadraticAlgebra A a b) ∣ algebraMap A _ z ↔ 2 ∣ z := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.re, ?_⟩
    simpa [two_mul] using congrArg QuadraticAlgebra.re hw
  · intro h
    simpa only [map_ofNat] using map_dvd (algebraMap A (QuadraticAlgebra A a b)) h

private def equivOfRange {A : Type*} [CommRing A] (n : ℕ) (f : A →+* D ⧸ J)
    (hr : Set.range (grDividedFrobenius F two_regular n) = Set.range f)
    (hk : RingHom.ker f = span {(2 : A)}) : gr F J n ≃+ A ⧸ span {(2 : A)} := by
  let g : gr F J n →+ f.range :=
    { toFun x := ⟨grDividedFrobenius F two_regular n x, by
        change _ ∈ Set.range f
        rw [← hr]
        exact ⟨x, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ _ _) }
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ h ↦ grDividedFrobenius_injective F two_regular n (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      change x ∈ Set.range f at hx
      rw [← hr] at hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, Subtype.ext rfl⟩
  exact (AddEquiv.ofBijective g hg).trans
    (((RingHom.quotientKerEquivRange f).symm.trans (Ideal.quotEquivOfEq hk)).toAddEquiv)

/-- The degree-zero piece is the coefficient ring modulo two. -/
def grZeroEquiv : gr F J 0 ≃+ R ⧸ span {(2 : R)} :=
  equivOfRange 0 _ range_grDividedFrobenius_zero (by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton, two_dvd_algebraMap_iff, two_dvd_algebraMap_iff, mem_span_singleton])

/-- Every positive piece is the additive group of the dual numbers modulo two. -/
def grSuccEquiv (n : ℕ) : gr F J (n + 1) ≃+ B ⧸ span {(2 : B)} :=
  equivOfRange (n + 1) _ (range_grDividedFrobenius_succ n) (by
    ext b
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton, two_dvd_algebraMap_iff, mem_span_singleton])

end TauCeti.Prismatic.QuadModel
