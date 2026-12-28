/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierFields
public import TauCeti.RingTheory.WittVector.Units
import TauCeti.RingTheory.Perfect.Basic

/-!
# Principal Cartier–Witt divisors

Bhatt, *Prismatic F-gauges*, Proposition 5.1.2 in the principal case.
For a p-nilpotent base, the two coordinate conditions on a vector are
equivalent to its being a generator of the ideal (p) over every perfect
field point. Over a perfect algebra the multiplying unit is unique.
-/

public section

universe u

namespace TauCeti.Prismatic.WCart

open WittVector

variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

/-- The two coordinate conditions defining the principal atlas of the Cartier–Witt stack. -/
structure IsDistinguishedWitt (x : WittVector p R) : Prop where
  nilpotent : IsNilpotent (x.coeff 0)
  unit : IsUnit (x.coeff 1)

variable {x : WittVector p R}

/-- The principal condition is preserved by arbitrary base change. -/
theorem IsDistinguishedWitt.map (hx : IsDistinguishedWitt x)
    {S : Type*} [CommRing S] (f : R →+* S) : IsDistinguishedWitt (WittVector.map f x) :=
  ⟨hx.nilpotent.map f, hx.unit.map f⟩

/-- Over a perfect ring the principal atlas consists of the associates of p. -/
theorem isDistinguishedWitt_iff_associated [CharP R p] [PerfectRing R p] :
    IsDistinguishedWitt x ↔ Associated (p : WittVector p R) x := by
  have := isReduced_of_perfectRing R p
  have h := WittVector.associated_p_pow_iff (x := x) (n := 1)
  simp only [pow_one, Nat.lt_one_iff, forall_eq] at h
  rw [h, ← isNilpotent_iff_eq_zero]
  exact ⟨fun hx ↦ ⟨hx.nilpotent, hx.unit⟩, fun hx ↦ ⟨hx.1, hx.2⟩⟩

/-- Over a perfect ring every principal divisor is uniquely isomorphic to the de Rham one. -/
theorem IsDistinguishedWitt.existsUnique_unit [CharP R p] [PerfectRing R p]
    (hx : IsDistinguishedWitt x) :
    ∃! a : (WittVector p R)ˣ, (p : WittVector p R) * a = x := by
  obtain ⟨a, ha⟩ := isDistinguishedWitt_iff_associated.mp hx
  refine ⟨a, ha, fun b hb ↦ Units.ext (sub_eq_zero.mp ?_)⟩
  apply WittVector.eq_zero_of_p_mul_eq_zero
  rw [mul_comm, mul_sub, ha, hb, sub_self]

/-- Perfect fields detect the principal coordinate conditions for any p-nilpotent base. -/
theorem isDistinguishedWitt_iff_perfect_points (h : IsNilpotent (p : R)) :
    IsDistinguishedWitt x ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      (f : R →+* K), Associated (p : WittVector p K) (WittVector.map f x) := by
  refine ⟨fun hx _ _ _ _ f ↦ isDistinguishedWitt_iff_associated.mp (hx.map f), fun hx ↦ ?_⟩
  constructor
  · refine (nilpotent_iff_perfect_points h).mpr fun K _ _ _ f ↦ ?_
    exact isNilpotent_iff_eq_zero.mp (isDistinguishedWitt_iff_associated.mpr (hx K f)).nilpotent
  · refine (isUnit_iff_perfect_points h).mpr fun K _ _ _ f ↦ ?_
    exact (isDistinguishedWitt_iff_associated.mpr (hx K f)).unit.ne_zero

/-- A de Rham divisor over a p-nilpotent base, including bases of mixed characteristic. -/
theorem isDistinguishedWitt_p (h : IsNilpotent (p : R)) :
    IsDistinguishedWitt (p : WittVector p R) := by
  refine (isDistinguishedWitt_iff_perfect_points h).mpr fun K _ _ _ f ↦ ?_
  rw [map_natCast]

/-- The Hodge–Tate representative. -/
theorem isDistinguishedWitt_verschiebung_one :
    IsDistinguishedWitt (verschiebung (1 : WittVector p R)) := by
  constructor
  · rw [verschiebung_coeff_zero]
    exact ⟨1, pow_one _⟩
  · rw [verschiebung_coeff_succ, one_coeff_zero]
    exact isUnit_one

theorem not_isDistinguishedWitt_teichmuller [Nontrivial R] (a : R) :
    ¬IsDistinguishedWitt (teichmuller p a) := by
  intro h
  have h' := h.unit
  rw [teichmuller_coeff_pos _ _ _ one_pos] at h'
  exact not_isUnit_zero h'

end TauCeti.Prismatic.WCart
