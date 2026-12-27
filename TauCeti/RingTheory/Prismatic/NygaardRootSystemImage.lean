/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRootSystemGraded
public import TauCeti.RingTheory.Prismatic.NygaardRootSystemCoordinates

/-!
# The divided Frobenius image in polynomial coordinates

On every graded piece the image is precisely the residue-zero summand.
In particular a power substitution of exponent greater than one misses the
class of `X` for every regular nonunit parameter.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal _root_.Polynomial

variable {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
  {d : R[X]} (hd : IsRegular (((expand R p) : R[X] →+* R[X]) d))

local notation "F" => ((expand R p) : R[X] →+* R[X])
local notation "J" => span {F d}
local notation "π" => Ideal.Quotient.mk J

/-- A residue in the target is in the image precisely when its coordinates off
the zeroth summand vanish in the source quotient. -/
theorem mem_range_grDividedFrobenius_expand_iff (n : ℕ) (f : R[X]) :
    π f ∈ Set.range (grDividedFrobenius F hd n) ↔
      ∀ i : Fin p, i.val ≠ 0 → d ∣ expandCoord hp i f := by
  constructor
  · rintro ⟨x, hx⟩ i hi
    obtain ⟨a, rfl⟩ := expandSymbol_surjective hp.ne' d n x
    rw [grDividedFrobenius_expandSymbol] at hx
    have h := Ideal.Quotient.eq.mp hx.symm
    rw [mem_span_singleton, dvd_expand_iff_coords hp] at h
    simpa only [expandCoord_sub, expandCoord_expand, ite_eq_right hi, sub_zero] using h i
  intro h
  let a := expandCoord hp ⟨0, hp⟩ f
  refine ⟨expandSymbol d n a, ?_⟩
  rw [grDividedFrobenius_expandSymbol, eq_comm, Ideal.Quotient.eq, mem_span_singleton,
    dvd_expand_iff_coords hp]
  intro i
  rw [expandCoord_sub, expandCoord_expand]
  split_ifs with hi
  · have he : i = ⟨0, hp⟩ := Fin.ext hi
    rw [he, show expandCoord hp ⟨0, hp⟩ f = a from rfl, sub_self]
    exact dvd_zero _
  · rw [sub_zero]
    exact h i hi

/-- The class of the new root is detected in the first nonconstant summand. -/
theorem X_notMem_range_grDividedFrobenius_expand (hp₁ : 1 < p)
    (hu : ¬IsUnit d) (n : ℕ) : π X ∉ Set.range (grDividedFrobenius F hd n) := by
  intro h
  let j : Fin p := ⟨1, hp₁⟩
  have h₁ := (mem_range_grDividedFrobenius_expand_iff hp₁.le hd n X).mp h j one_ne_zero
  have he := expandCoord_X_pow (R := R) hp₁.le j j
  change expandCoord hp₁.le j (X ^ 1 : R[X]) = _ at he
  rw [pow_one, ite_eq_left rfl] at he
  exact hu (isUnit_iff_dvd_one.mpr (he ▸ h₁))

end TauCeti.Prismatic.Nygaard
