/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Radicals of ideals in a finite product of rings

The ideal `Ideal.pi I` of a product of rings consists of the families `x` with `x i ∈ I i` for all
`i`. If the product is finite, then its radical is the product of the radicals of the ideals `I i`.
For an infinite product this fails, since the exponents need not be bounded.

## Main results

* `Ideal.radical_pi`: the radical of a finite product of ideals is the product of the radicals.
* `Ideal.IsRadical.pi`: a product of radical ideals is radical, for any index set.
-/

public section

namespace Ideal

variable {ι : Type*} {R : ι → Type*} [∀ i, CommSemiring (R i)]

/-- The radical of a finite product of ideals is the product of the radicals. -/
theorem radical_pi [Finite ι] (I : ∀ i, Ideal (R i)) :
    (Ideal.pi I).radical = Ideal.pi fun i ↦ (I i).radical := by
  ext x
  refine ⟨fun ⟨n, hn⟩ ↦ (mem_pi _ _).mpr fun i ↦ ⟨n, (mem_pi _ _).mp hn i⟩, fun h ↦ ?_⟩
  cases nonempty_fintype ι
  choose n hn using (mem_pi _ _).mp h
  exact ⟨Finset.univ.sup n, (mem_pi _ _).mpr fun i ↦
    Ideal.pow_mem_of_pow_mem _ (hn i) (Finset.le_sup (Finset.mem_univ i))⟩

/-- A product of radical ideals is radical. -/
theorem IsRadical.pi {I : ∀ i, Ideal (R i)} (h : ∀ i, (I i).IsRadical) :
    (Ideal.pi I).IsRadical := fun _ ⟨n, hn⟩ ↦
  (mem_pi _ _).mpr fun i ↦ h i ⟨n, (mem_pi _ _).mp hn i⟩

end Ideal
