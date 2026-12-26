/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Localization

/-!
# Residue fields of perfect rings

Let `p` be a prime and `A` a perfect ring in which `p = 0`. The residue field of `A` at a prime
ideal is a localization of a reduced quotient of `A`, and it is therefore a perfect field.

## Main results

* `PerfectRing.perfectField_residueField`: the residue fields of a perfect ring are perfect fields.
-/

public section

/-- **The residue fields of a perfect ring are perfect.** If `A` is a perfect ring in which
`p = 0`, then the residue field of `A` at every prime ideal is a perfect field. -/
theorem PerfectRing.perfectField_residueField {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime]
    [PerfectRing A p] (hA : (p : A) = 0) (𝔭 : Ideal A) [𝔭.IsPrime] :
    PerfectField 𝔭.ResidueField := by
  have := (Ideal.Quotient.mk 𝔭).domain_nontrivial
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hA
  have : CharP (A ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    (by rw [← map_natCast (Ideal.Quotient.mk 𝔭), hA, map_zero])
  have : CharP 𝔭.ResidueField p :=
    charP_of_injective_algebraMap (Ideal.injective_algebraMap_quotient_residueField 𝔭) p
  have := Ideal.IsRadical.perfectRing_quotient (I := 𝔭) p (Ideal.IsPrime.isRadical inferInstance)
  have := IsLocalization.perfectRing p (nonZeroDivisors (A ⧸ 𝔭)) 𝔭.ResidueField
  exact PerfectRing.toPerfectField _ p
