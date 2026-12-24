/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Flat.Basic

import TauCeti.RingTheory.Flat.BaseChangeSubmodule
import TauCeti.RingTheory.Flat.Reduced.PrimeDetection
import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Perfect fields detect elements of flat modules over reduced rings

Let `A` be a reduced ring in which `p = 0`, for a prime number `p`. Every prime ideal of `A` is the
kernel of a homomorphism to a perfect field, and prime ideals detect the elements of a flat
`A`-module `P` (`Module.Flat.exists_isPrime_notMem_smul_top`). So two elements of `P` are equal if
they have the same image in `K ⊗[A] P` for every perfect field `K` over `A`. No finiteness of `P` is
assumed. For `P = A` this is `TauCeti.eq_zero_of_forall_map_perfectField_eq_zero`.

## Main result

* `Module.Flat.eq_of_forall_perfectField_one_tmul_eq`: perfect fields detect elements of `P`.
-/

public section

open TensorProduct

universe u

/-- **Perfect fields detect elements of flat modules.** Let `A` be a reduced ring in which `p = 0`,
and `P` a flat `A`-module. Two elements of `P` are equal if they have the same image in `K ⊗[A] P`
for every perfect field `K` over `A`. It suffices to consider fields in the universe of `A`. -/
theorem Module.Flat.eq_of_forall_perfectField_one_tmul_eq (p : ℕ) [Fact p.Prime] {A : Type u}
    [CommRing A] [IsReduced A] (hA : (p : A) = 0) {P : Type*} [AddCommGroup P] [Module A P]
    [Module.Flat A P] {x y : P} (h : ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      [Algebra A K], (1 : K) ⊗ₜ[A] x = 1 ⊗ₜ y) : x = y := by
  by_contra hxy
  obtain ⟨𝔭, _, hx⟩ := exists_isPrime_notMem_smul_top (A := A) (sub_ne_zero.2 hxy)
  obtain ⟨K, _, _, _, φ, rfl⟩ := 𝔭.exists_ringHom_perfectField_ker_eq hA
  let := φ.toAlgebra
  refine hx (mem_smul_top_of_one_tmul_mem (S := K)
    (Ideal.comap_mono ((Ideal.map_eq_bot_iff_le_ker _).2 le_rfl).le) ?_)
  rw [tmul_sub, h K, sub_self]
  exact zero_mem _
