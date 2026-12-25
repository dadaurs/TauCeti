/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Length
import TauCeti.LinearAlgebra.TensorProduct.Tower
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

* `Submodule.baseChange_ideal_smul_top`: the extension of `I M` is `(I S) (S ⊗ M)`.
* `IsLocalRing.length_baseChange_quotient_pow_smul_top`: the lengths of `M ⧸ 𝔪 ^ k M` are preserved.
-/

public section

open TensorProduct

/-- For an ideal `I` of `R`, the scalar extension to `S` of the submodule `I M` of `M` is the
submodule `(I S) (S ⊗ M)` of `S ⊗ M`. -/
theorem Submodule.baseChange_ideal_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [CommRing S] [Algebra R S] (I : Ideal R) :
    (I • (⊤ : Submodule R M)).baseChange S = I.map (algebraMap R S) • ⊤ := by
  refine le_antisymm ?_ (Submodule.smul_le.mpr fun s hs x _ ↦ ?_)
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.smul_induction_on hx (fun r hr m _ ↦ ?_) fun y z hy hz ↦ ?_
    · rw [SetLike.mem_coe, mk_apply, tmul_smul, ← algebraMap_smul S r ((1 : S) ⊗ₜ[R] m)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) trivial
    · rw [map_add]
      exact add_mem hy hz
  · suffices I.map (algebraMap R S) ≤ ((I • (⊤ : Submodule R M)).baseChange S).colon ⊤ from
      Submodule.mem_colon.mp (this hs) x trivial
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ Submodule.mem_colon.mpr fun x _ ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [smul_add]
      exact add_mem (hx trivial) (hy trivial)
    | tmul a m =>
      rw [algebraMap_smul, ← tmul_smul]
      exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.smul_mem_smul hr trivial)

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
  rw [← h, ← Ideal.map_pow, ← Submodule.baseChange_ideal_smul_top]
  refine (AlgebraTensorModule.tensorQuotientEquiv (R := R) S R S _).symm.length_eq.trans ?_
  rw [length_baseChange, h, Ideal.length_quotient_eq_one, mul_one]

end IsLocalRing
