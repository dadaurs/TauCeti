/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Length
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.Length

/-!
# Lengths of `M ⧸ 𝔪 ^ k M` under scalar extension

Let `R → S` be a flat homomorphism of local rings such that the maximal ideal of `R` generates that
of `S`, for instance the map `W(K) → W(L)` of rings of Witt vectors given by an extension of perfect
fields of characteristic `p`. Scalar extension along such a map preserves lengths
(`IsLocalRing.length_baseChange`). This file states the consequence for the quotients of a module by
the powers of the maximal ideal: `(S ⊗ M) ⧸ 𝔪_S ^ k (S ⊗ M)` and `M ⧸ 𝔪_R ^ k M` have the same
length. Over discrete valuation rings, these lengths determine the elementary divisors of a module
of finite length, so scalar extension does not change them.

## Main results

* `IsLocalRing.length_baseChange_quotient_pow_smul_top`: the lengths of `M ⧸ 𝔪 ^ k M` are preserved.
-/

public section

open TensorProduct

namespace IsLocalRing

/-- **Scalar extension preserves the lengths of `M ⧸ 𝔪 ^ k M`** along a flat homomorphism `R → S` of
local rings such that the maximal ideal of `R` generates that of `S`. The lengths may be
infinite. -/
theorem length_baseChange_quotient_pow_smul_top {R S M : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Flat R S] [AddCommGroup M] [Module R M]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (k : ℕ) :
    Module.length S ((S ⊗[R] M) ⧸ maximalIdeal S ^ k • (⊤ : Submodule S (S ⊗[R] M))) =
      Module.length R (M ⧸ maximalIdeal R ^ k • (⊤ : Submodule R M)) := by
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae _).out 1 3).mpr h.le
  rw [← h, ← Submodule.baseChange_pow_smul_top]
  refine (AlgebraTensorModule.tensorQuotientEquiv (R := R) S R S _).symm.length_eq.trans ?_
  rw [length_baseChange, h, Ideal.length_quotient_eq_one, mul_one]

end IsLocalRing
