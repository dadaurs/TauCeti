/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Prismatic.NygaardGrMap

/-!
# The comparison square under a change of generators

When a map takes a generator d to c times a generator e, the comparison
by divided Frobenius acquires a factor c to the power of the grade. If
the reduction map is injective and c remains regular modulo e, the map
of every graded piece is injective. Transitions commute strictly when
the map respects generators.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B}
  {f : A →+* B} {d a : A} {e c b u : B}
  (hf : f.comp φ = ψ.comp f) (hJ : (span {d}).map f ≤ span {e})
  (hd : IsRegular d) (he : IsRegular e)
  {i j : ℕ}

local notation "G" => gr φ (span {(d : A)})
local notation "ρ" => Ideal.quotientMap (span {(e : B)}) f (map_le_iff_le_comap.mp hJ)
local notation "π" => Ideal.Quotient.mk (span {(e : B)})

include hf hd he

/-- The comparison square for semilinear maps on arbitrary classes. -/
theorem grDividedFrobenius_grMap (hc : f d = c * e) (x : G i) :
    grDividedFrobenius ψ he i (grMap hf hJ i x) = π c ^ i * ρ (grDividedFrobenius φ hd i x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [grMap_mk, grDividedFrobenius_mk, grDividedFrobenius_mk]
  change π (dividedFrobenius ψ he i (filMap hf hJ i x)) =
    π c ^ i * ρ (Ideal.Quotient.mk (span {d}) (dividedFrobenius φ hd i x))
  rw [Ideal.quotientMap_mk, ← map_pow, ← map_mul]
  apply congrArg π
  rw [dividedFrobenius_eq_iff, ← mul_assoc, mul_comm (e ^ i), ← mul_pow, ← hc,
    ← map_pow, ← map_mul, pow_mul_dividedFrobenius, filMap_apply]
  exact DFunLike.congr_fun hf (x : A)

/-- Compatibility with the increasing sequence of images up to the
change of generator. The factor is the power of a preimage of c. -/
theorem grMap_grTransition_mul (hc : f d = c * e) (hu : ψ u = c)
    (ha : φ a = d) (hb : ψ b = e) (h : i ≤ j) (x : G i) :
    grMap hf hJ j (grTransition ha h x) =
      u ^ (j - i) • grTransition hb h (grMap hf hJ i x) := by
  apply grDividedFrobenius_injective ψ he j
  rw [grDividedFrobenius_grMap hf hJ hd he hc, grDividedFrobenius_grTransition,
    map_smulₛₗ, map_pow, hu, grDividedFrobenius_grTransition,
    grDividedFrobenius_grMap hf hJ hd he hc]
  change _ = π (c ^ (j - i)) * _
  rw [map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- With matching generators, transition maps are natural even when
the two chosen preimages do not match. -/
theorem grMap_grTransition (hc : f d = e) (ha : φ a = d) (hb : ψ b = e)
    (h : i ≤ j) (x : G i) :
    grMap hf hJ j (grTransition ha h x) =
      grTransition hb h (grMap hf hJ i x) := by
  simpa only [one_pow, one_smul] using
    grMap_grTransition_mul hf hJ hd he (hc.trans (one_mul e).symm) (map_one ψ) ha hb h x

/-- Faithfulness on the reduction and a regular change of generator
suffice for injectivity in all degrees. -/
theorem grMap_injective_of_reduction (hc : f d = c * e)
    (hu : IsRegular (π c)) (hinj : Function.Injective ρ) (i : ℕ) :
    Function.Injective (grMap hf hJ i) := by
  intro x y h
  have hh := congrArg (grDividedFrobenius ψ he i) h
  rw [grDividedFrobenius_grMap hf hJ hd he hc, grDividedFrobenius_grMap hf hJ hd he hc] at hh
  exact grDividedFrobenius_injective φ hd i (hinj ((hu.pow i).left hh))

/-- Reflection of the entire Nygaard filtration can therefore be checked
using a single quotient. -/
theorem comap_fil_of_reduction_injective (hc : f d = c * e)
    (hu : IsRegular (π c)) (hinj : Function.Injective ρ) (i : ℕ) :
    (fil ψ (span {e}) i).comap f = fil φ (span {d}) i :=
  ((forall_grMap_injective_iff hf hJ).mp
    (grMap_injective_of_reduction hf hJ hd he hc hu hinj) i).symm

end TauCeti.Prismatic.Nygaard
