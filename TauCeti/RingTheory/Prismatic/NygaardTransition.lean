/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# Transition maps for Nygaard graded pieces

If `φ e = d`, multiplication by `e ^ (j - i)` maps the i-th Nygaard graded
piece to the j-th for `i ≤ j`. For regular d these maps are injective, and
the graded divided Frobenius maps identify them with inclusions of
subgroups of the reduction. They are independent of the chosen preimage.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {B : Type*} [CommRing B] {φ : B →+* B} {d e : B} (he : φ e = d)
  {i j k : ℕ}

local notation "J" => span {(d : B)}
local notation "F" => fil φ J

include he in
/-- Multiplication by a power of a preimage raises the filtration index. -/
theorem pow_sub_mul_mem_fil (h : i ≤ j) {x : B} (hx : x ∈ F i) :
    e ^ (j - i) * x ∈ F j := by
  rw [mem_fil_iff, map_mul, map_pow, he]
  have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_span_singleton_self d) (j - i))
    (mem_fil_iff.mp hx)
  rwa [← pow_add, Nat.sub_add_cancel h] at hm

/-- The map of filtered terms given by a power of the preimage. -/
def filTransition (h : i ≤ j) : F i →ₗ[B] F j where
  toFun x := ⟨e ^ (j - i) * x, pow_sub_mul_mem_fil he h x.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_left_comm _ _ _)

theorem filTransition_apply (h : i ≤ j) (x : F i) :
    (filTransition he h x : B) = e ^ (j - i) * x := by rfl

/-- Multiplication by the preimage on the associated graded, in arbitrary degrees. -/
def grTransition (h : i ≤ j) : gr φ J i →ₗ[B] gr φ J j :=
  Submodule.mapQ _ _ (filTransition he h) (by
    intro x hx
    have hm := pow_sub_mul_mem_fil he (Nat.succ_le_succ h)
      (show (x : B) ∈ F (i + 1) from hx)
    rw [Nat.succ_sub_succ_eq_sub] at hm
    exact hm)

theorem grTransition_mk (h : i ≤ j) (x : F i) :
    grTransition he h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (filTransition he h x) := by
  rfl

@[simp]
theorem grTransition_refl (i : ℕ) : grTransition he (le_refl i) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [grTransition_mk, LinearMap.id_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by
    rw [filTransition_apply, Nat.sub_self, pow_zero, one_mul]))

theorem grTransition_comp (h : i ≤ j) (h' : j ≤ k) :
    (grTransition he h').comp (grTransition he h) = grTransition he (h.trans h') := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.comp_apply, grTransition_mk, grTransition_mk, grTransition_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [filTransition_apply, filTransition_apply, filTransition_apply, ← mul_assoc, ← pow_add,
    Nat.sub_add_sub_cancel h' h]

variable (hd : IsRegular d)

include he in
/-- Dividing by the additional factors of d cancels the transition. -/
theorem dividedFrobenius_filTransition (h : i ≤ j) (x : F i) :
    dividedFrobenius φ hd j (filTransition he h x) = dividedFrobenius φ hd i x := by
  rw [dividedFrobenius_eq_iff, filTransition_apply, map_mul, map_pow, he,
    ← pow_mul_dividedFrobenius hd x, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

@[simp]
theorem grDividedFrobenius_grTransition (h : i ≤ j) (x : gr φ J i) :
    grDividedFrobenius φ hd j (grTransition he h x) = grDividedFrobenius φ hd i x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [grTransition_mk, grDividedFrobenius_mk, grDividedFrobenius_mk,
    dividedFrobenius_filTransition]

include hd in
/-- For regular d, all transition maps are injective. -/
theorem grTransition_injective (h : i ≤ j) : Function.Injective (grTransition he h) := by
  intro x y hxy
  apply grDividedFrobenius_injective φ hd i
  simpa only [grDividedFrobenius_grTransition] using congrArg (grDividedFrobenius φ hd j) hxy

include hd in
/-- Regularity also removes the choice of the Frobenius preimage. -/
theorem grTransition_eq {e' : B} (he' : φ e' = d) (h : i ≤ j) :
    grTransition he h = grTransition he' h := by
  apply LinearMap.ext
  intro x
  apply grDividedFrobenius_injective φ hd j
  rw [grDividedFrobenius_grTransition, grDividedFrobenius_grTransition]

include he in
/-- Divided Frobenius identifies the transition range with the earlier image. -/
theorem mem_range_grTransition_iff (h : i ≤ j) (y : gr φ J j) :
    y ∈ LinearMap.range (grTransition he h) ↔
      grDividedFrobenius φ hd j y ∈ Set.range (grDividedFrobenius φ hd i) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (grDividedFrobenius_grTransition he hd h x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, grDividedFrobenius_injective φ hd j ?_⟩
    rw [grDividedFrobenius_grTransition, hx]

include he in
/-- The images of graded divided Frobenius form an increasing filtration
whenever the orientation has a Frobenius preimage. -/
theorem monotone_range_grDividedFrobenius :
    Monotone fun n ↦ Set.range (grDividedFrobenius φ hd n) := by
  rintro m n h _ ⟨x, rfl⟩
  exact ⟨grTransition he h x, grDividedFrobenius_grTransition he hd h x⟩

end TauCeti.Prismatic.Nygaard
