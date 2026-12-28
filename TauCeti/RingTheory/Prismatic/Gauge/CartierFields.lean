/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Perfect field tests for Cartier–Witt divisors

For a ring in which p is nilpotent the perfected residue fields detect
nilpotence as well as the unit-ideal condition. The testing fields can
be taken in the universe of the base ring.
-/

public section

universe u

namespace TauCeti.Prismatic.WCart

variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

/-- Every prime of a p-nilpotent ring is the kernel of a perfect field point. -/
theorem exists_perfect_point (h : IsNilpotent (p : R)) (J : Ideal R) [J.IsPrime] :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p)
      (f : R →+* K), ∀ x, f x = 0 ↔ x ∈ J := by
  let L := FractionRing (R ⧸ J)
  let g := (algebraMap (R ⧸ J) L).comp (Ideal.Quotient.mk J)
  have : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast g]
    exact isNilpotent_iff_eq_zero.mp (h.map g))
  let i := algebraMap L (AlgebraicClosure L)
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, i.comp g, fun x ↦ ?_⟩
  have hi : Function.Injective (algebraMap (R ⧸ J) L) := IsFractionRing.injective _ _
  rw [RingHom.comp_apply, map_eq_zero_iff i i.injective]
  change algebraMap (R ⧸ J) L (Ideal.Quotient.mk J x) = 0 ↔ _
  rw [map_eq_zero_iff _ hi, Ideal.Quotient.eq_zero_iff_mem]

/-- Nilpotence can be tested at perfect field points. -/
theorem nilpotent_iff_perfect_points (h : IsNilpotent (p : R)) {x : R} :
    IsNilpotent x ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      (f : R →+* K), f x = 0 := by
  constructor
  · exact fun hx _ _ _ _ f ↦ isNilpotent_iff_eq_zero.mp (hx.map f)
  · intro hx
    refine nilpotent_iff_mem_prime.mpr fun J hJ ↦ ?_
    obtain ⟨K, _, _, _, f, hf⟩ := exists_perfect_point h J
    exact (hf x).mp (hx K f)

/-- The unit ideal condition on a family can be tested at perfect field points. -/
theorem span_range_eq_top_iff_perfect_points (h : IsNilpotent (p : R)) {ι : Type*} (x : ι → R) :
    Ideal.span (Set.range x) = ⊤ ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      (f : R →+* K), ∃ i, f (x i) ≠ 0 := by
  constructor
  · intro hx K _ _ _ f
    by_contra! he
    have hle : Ideal.span (Set.range x) ≤ RingHom.ker f :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he i)
    exact one_ne_zero (α := K) ((map_one f).symm.trans
      (show f 1 = 0 from hle (hx.symm ▸ Submodule.mem_top)))
  · intro hx
    by_contra he
    obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ he
    obtain ⟨K, _, _, _, f, hf⟩ := exists_perfect_point h J
    obtain ⟨i, hi⟩ := hx K f
    exact hi ((hf _).mpr (hle (Ideal.subset_span (Set.mem_range_self i))))

/-- Units can be tested at perfect field points. -/
theorem isUnit_iff_perfect_points (h : IsNilpotent (p : R)) {x : R} :
    IsUnit x ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      (f : R →+* K), f x ≠ 0 := by
  simpa [Ideal.span_singleton_eq_top] using
    span_range_eq_top_iff_perfect_points h (fun _ : Unit ↦ x)

end TauCeti.Prismatic.WCart
