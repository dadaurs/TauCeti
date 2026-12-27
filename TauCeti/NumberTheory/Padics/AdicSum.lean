/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.ContinuousSum
public import TauCeti.RingTheory.AdicCompletion.InitialTopology

/-!
# Continuous summation with adically complete coefficients

View a complete module as a closed subgroup of the product of its reductions.
If the ideal contains the prime, summation extends continuously along the
natural numbers in the p-adic integers.
-/

public section

open Topology TopologicalSpace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {I : Ideal R} [IsAdicComplete I M]

/-- Simultaneous reduction embeds an adically complete module as a closed subspace. -/
theorem Ideal.isClosedEmbedding_mkQ_pow_smul_top (hI : I.FG) :
    letI := I.adicModuleTopology M
    letI (n : ℕ) : TopologicalSpace (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⊥
    IsClosedEmbedding fun (x : M) (n : ℕ) ↦ (I ^ n • (⊤ : Submodule R M)).mkQ x := by
  let := I.adicModuleTopology M
  let (n : ℕ) : TopologicalSpace (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⊥
  let := I.adicModuleTopology (AdicCompletion I M)
  have he := AdicCompletion.isClosedEmbedding_eval (M := M) hI
  refine ⟨⟨⟨?_⟩, he.injective.comp (AdicCompletion.of_injective I M)⟩, ?_⟩
  · rw [Ideal.adicModuleTopology_eq_iInf_induced, Pi.topologicalSpace,
      induced_iInf]
    simp only [induced_compose, Function.comp_def]
  · let q := fun (x : AdicCompletion I M) n ↦ AdicCompletion.eval I M n x
    change IsClosed (Set.range (q ∘ AdicCompletion.of I M))
    rw [Set.range_comp, (AdicCompletion.of_surjective I M).range_eq, Set.image_univ]
    exact he.isClosed_range

theorem PadicInt.exists_continuous_sum_adic {p : ℕ} [Fact p.Prime] [t : TopologicalSpace M]
    (hM : t = I.adicModuleTopology M) (hI : I.FG) (hp : (p : R) ∈ I)
    (f : ℤ_[p] → M) (hf : Continuous f) :
    ∃ F : ℤ_[p] → M, Continuous F ∧ ∀ n : ℕ, F n = ∑ i ∈ Finset.range n, f i := by
  subst t
  let := I.adicModuleTopology M
  let (n : ℕ) : TopologicalSpace (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⊥
  have (n : ℕ) : DiscreteTopology (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⟨rfl⟩
  refine exists_continuous_sum_of_isClosedEmbedding
    (fun n ↦ (I ^ n • (⊤ : Submodule R M)).mkQ.toAddMonoidHom)
    (Ideal.isClosedEmbedding_mkQ_pow_smul_top hI) ?_ f hf
  intro n
  refine ⟨n, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := (I ^ n • (⊤ : Submodule R M)).mkQ_surjective x
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, ← map_smul,
    ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) (Submodule.mem_top : y ∈ ⊤)

end
