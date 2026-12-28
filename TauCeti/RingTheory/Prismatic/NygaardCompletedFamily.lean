/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRegularCompletionMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Algebra.Basic

/-!
# Presenting a complete algebra by a family on the special fibre

A span that generates modulo `p` and reflects divisibility of all
coefficients gives a basis after completing the direct sum. The
result specifies the comparison on every finite linear combination.
-/

public noncomputable section

open Ideal AdicCompletion
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {S L ι : Type*} [CommRing S] [CommRing L] [Algebra S L] {g : ι → L}
  (p : ℕ) (hp : IsLeftRegular (p : L))
  (hi : ∀ (s : Finset ι) (c : ι → S), (p : L) ∣ ∑ i ∈ s, c i • g i →
    ∀ i ∈ s, (p : S) ∣ c i)
  (hs : ∀ x : L, ∃ y ∈ Submodule.span S (Set.range g), (p : L) ∣ x - y)

local notation "I" => span (singleton (p : S))
local notation "F" => Finsupp.linearCombination S g

include hi in
theorem linearCombination_reflects (x : ι →₀ S) (y : L) (h : F x = (p : S) • y) :
    ∃ z, x = (p : S) • z := by
  rw [Algebra.smul_def, map_natCast] at h
  have hd := hi x.support x ⟨y, h⟩
  choose! c hc using hd
  refine ⟨∑ i ∈ x.support, Finsupp.single i (c i), ?_⟩
  rw [Finset.smul_sum]
  refine x.sum_single.symm.trans ?_
  exact Finset.sum_congr rfl fun i hmem ↦ by rw [Finsupp.smul_single', hc i hmem]

include hs in
theorem linearCombination_surjective_mod :
    Function.Surjective ((Submodule.mkQ ((I) • ⊤)).comp (F)) := by
  intro a
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨y, hy, z, hz⟩ := hs x
  rw [← Finsupp.range_linearCombination] at hy
  obtain ⟨c, rfl⟩ := hy
  refine ⟨c, Eq.symm ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.ideal_span_singleton_smul]
  refine ⟨z, Submodule.mem_top, ?_⟩
  change (p : S) • z = _
  rw [Algebra.smul_def, map_natCast, hz]

include hp in
theorem regular_natCast_smul : IsSMulRegular L (p : S) := by
  intro a b h
  apply hp
  simpa only [Algebra.smul_def, map_natCast] using h

variable [IsAdicComplete (span {(p : S)}) L]

/-- The completed direct sum maps isomorphically onto the target. -/
def completedFamilyEquiv : AdicCompletion (I) (ι →₀ S) ≃ₗ[S] L :=
  regularCompletionEquiv (regular_natCast_smul (S := S) p hp)
    (linearCombination_reflects p hi) (linearCombination_surjective_mod p hs)

theorem completedFamilyEquiv_of (c : ι →₀ S) :
    completedFamilyEquiv p hp hi hs (of (I) _ c) = F c :=
  regularCompletionEquiv_of _ _ _ c

theorem completedFamilyEquiv_single (i : ι) :
    completedFamilyEquiv p hp hi hs (of (I) _ (Finsupp.single i 1)) = g i := by
  rw [completedFamilyEquiv_of, Finsupp.linearCombination_single, one_smul]

end TauCeti.Prismatic.Nygaard
