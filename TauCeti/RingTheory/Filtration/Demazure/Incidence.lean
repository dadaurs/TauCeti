/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.ScalarMultiple

/-!
# The first step of a Demazure filtration as an incidence condition

Let `R` be a discrete valuation ring with maximal ideal `𝔪 = (ϖ)`, and let `M` be an `R`-module of
length `∑ j, μ j`. By `Ideal.DemazureFiltration.equivSigma`, a submodule `P` of `M` that contains
`𝔪 M`, with `M ⧸ P` of length `#{j | 0 < μ j}`, is the first step of a Demazure filtration of type
`μ` on `M` exactly when `P` carries one of type `μ - 1`. This file shows that this is a condition
on the position of the subspace `P ⧸ 𝔪 M` of the residue field vector space `M ⧸ 𝔪 M` with respect
to the increasing chain of the subspaces

`C k = {x | ϖ ^ k x ∈ 𝔪 ^ (k + 1) M} ⧸ 𝔪 M`,

the kernels of `ϖ ^ k : M ⧸ 𝔪 M → 𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M`, which do not depend on `P`: the
intersections of `P ⧸ 𝔪 M` with the `C k` must have at least certain dimensions, which are
determined by `μ` and the type of `M`. So the possible first steps form a locus in a Grassmannian
which is cut out by incidence conditions with a chain of subspaces.

The dimension of `(P ⧸ 𝔪 M) ⊓ C k` is written as the length over `R` of the quotient of
`P ⊓ {x | ϖ ^ k x ∈ 𝔪 ^ (k + 1) M}` by `𝔪 M`. The condition comes from the formula
`ℓ(P ⧸ 𝔪 ^ k P) + ℓ(M ⧸ 𝔪 M) = ℓ(M ⧸ 𝔪 ^ (k + 1) M) + dim ((P ⧸ 𝔪 M) ⊓ C k)`
(`TauCeti.length_quotient_smul_top_add_length_quotient`) and the criterion
`∑ j, min k (μ j) ≤ ℓ(M ⧸ 𝔪 ^ k M)` for the existence of a Demazure filtration.

## Main results

* `Ideal.DemazureFiltration.nonempty_iff_sum_min_le_length`: `M` carries a Demazure filtration of
  type `μ` exactly when it has length `∑ j, μ j` and `∑ j, min k (μ j) ≤ ℓ(M ⧸ 𝔪 ^ k M)` for
  every `k`.
* `Ideal.DemazureFiltration.nonempty_sub_one_iff_of_length_eq`: the incidence condition for a
  Demazure filtration of type `μ - 1` on `P`, in terms of the lengths of the `M ⧸ 𝔪 ^ k M`.
* `Ideal.DemazureFiltration.nonempty_sub_one_iff_of_linearEquiv`: the same condition for
  `M ≃ ∏ l, R ⧸ 𝔪 ^ ν l`, in terms of `ν`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.14.
-/

public section

open Finset IsLocalRing

namespace Ideal

namespace DemazureFiltration

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {M : Type*}
  [AddCommGroup M] [Module R M] {κ : Type*} [Fintype κ] {μ : κ → ℕ}

/-- Over a discrete valuation ring with maximal ideal `𝔪`, a module `M` carries a Demazure
filtration of type `μ` exactly when it has length `∑ j, μ j` and the length of `M ⧸ 𝔪 ^ k M` is at
least `∑ j, min k (μ j)` for every `k`. For `M ≃ ∏ l, R ⧸ 𝔪 ^ ν l` this is
`Ideal.DemazureFiltration.nonempty_iff_sum_min_le`. -/
theorem nonempty_iff_sum_min_le_length :
    Nonempty ((maximalIdeal R).DemazureFiltration μ M) ↔
      Module.length R M = (∑ j, μ j : ℕ) ∧ ∀ k, ((∑ j, min k (μ j) : ℕ) : ℕ∞) ≤
        Module.length R (M ⧸ maximalIdeal R ^ k • (⊤ : Submodule R M)) := by
  refine ⟨fun ⟨F⟩ ↦ ⟨F.length_eq_sum, F.sum_min_le_length_quotient_pow_smul_top⟩, fun ⟨hM, h⟩ ↦ ?_⟩
  -- A module of finite length is `∏ i, R ⧸ 𝔪 ^ e i` for some `e`.
  obtain ⟨n, e, -, ⟨f⟩⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_linearEquiv_pi_elementaryDivisors
      (Module.length_ne_top_iff.1 (hM.trans_ne (ENat.natCast_ne_top _)))
  rw [f.length_eq, TauCeti.IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal] at hM
  simp_rw [TauCeti.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal_smul_top f] at h
  exact (nonempty_iff_sum_min_le f).2 ⟨mod_cast hM.symm, fun k ↦ mod_cast h k⟩

variable {ϖ : R} (hϖ : Irreducible ϖ) {P : Submodule R M}
  (hP : maximalIdeal R • (⊤ : Submodule R M) ≤ P)

include hϖ hP in
/-- For `𝔪 M ≤ P`, the length of `P ⧸ 𝔪 ^ k P` in terms of the intersection of `P ⧸ 𝔪 M` with the
kernel of `ϖ ^ k : M ⧸ 𝔪 M → 𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M`. -/
private theorem length_quotient_pow_smul_top_add_length_quotient (k : ℕ) :
    Module.length R (↥P ⧸ maximalIdeal R ^ k • (⊤ : Submodule R P)) +
        Module.length R (M ⧸ maximalIdeal R • (⊤ : Submodule R M)) =
      Module.length R (M ⧸ maximalIdeal R ^ (k + 1) • (⊤ : Submodule R M)) +
        Module.length R (↥(P ⊓ (maximalIdeal R ^ (k + 1) • (⊤ : Submodule R M)).comap
          (ϖ ^ k • LinearMap.id)) ⧸
            (maximalIdeal R • (⊤ : Submodule R M)).comap (Submodule.subtype _)) := by
  have hk : maximalIdeal R ^ k = span {ϖ ^ k} := by
    rw [hϖ.maximalIdeal_eq, span_singleton_pow]
  have h := TauCeti.length_quotient_smul_top_add_length_quotient (ϖ ^ k) hP
  rwa [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul, ← hk,
    ← Submodule.mul_smul, ← pow_succ] at h

include hϖ hP in
/-- **The incidence condition for the first step.** Over a discrete valuation ring with maximal
ideal `𝔪 = (ϖ)`, let `M` have length `∑ j, μ j` and let `P` be a submodule containing `𝔪 M`, with
`M ⧸ P` of length `#{j | 0 < μ j}`. Then `P` carries a Demazure filtration of type `μ - 1` if and
only if, for every `k`, the subspace `P ⧸ 𝔪 M` of `M ⧸ 𝔪 M` meets the kernel of
`ϖ ^ k : M ⧸ 𝔪 M → 𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M` in a subspace of dimension at least
`∑ j, min k (μ j - 1) + ℓ(M ⧸ 𝔪 M) - ℓ(M ⧸ 𝔪 ^ (k + 1) M)`. -/
theorem nonempty_sub_one_iff_of_length_eq (hM : Module.length R M = (∑ j, μ j : ℕ))
    (hlen : Module.length R (M ⧸ P) = #{j | 0 < μ j}) :
    Nonempty ((maximalIdeal R).DemazureFiltration (μ - 1) P) ↔
      ∀ k, ((∑ j, min k (μ j - 1) : ℕ) : ℕ∞) +
          Module.length R (M ⧸ maximalIdeal R • (⊤ : Submodule R M)) ≤
        Module.length R (M ⧸ maximalIdeal R ^ (k + 1) • (⊤ : Submodule R M)) +
          Module.length R (↥(P ⊓ (maximalIdeal R ^ (k + 1) • (⊤ : Submodule R M)).comap
            (ϖ ^ k • LinearMap.id)) ⧸
              (maximalIdeal R • (⊤ : Submodule R M)).comap (Submodule.subtype _)) := by
  have hMP := Submodule.length_eq_length_add_length_quotient P
  have hsum : ∑ j, μ j = ∑ j, (μ - 1) j + #{j | 0 < μ j} := by
    rw [card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, Pi.one_apply]; split_ifs <;> omega
  have hPlen : Module.length R P = (∑ j, (μ - 1) j : ℕ) := by
    rw [hM, hlen, hsum, Nat.cast_add] at hMP
    exact (WithTop.add_right_cancel (ENat.natCast_ne_top _) hMP).symm
  have hfin : Module.length R (M ⧸ maximalIdeal R • (⊤ : Submodule R M)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hM.trans_ne (ENat.natCast_ne_top _))
      (Module.length_le_of_surjective _ (Submodule.mkQ_surjective _))
  rw [nonempty_iff_sum_min_le_length, and_iff_right hPlen]
  refine forall_congr' fun k ↦ ?_
  rw [← length_quotient_pow_smul_top_add_length_quotient hϖ hP k]
  exact (ENat.add_le_add_iff_right hfin).symm

include hϖ hP in
/-- **The incidence condition for the first step, by types.** Over a discrete valuation ring with
maximal ideal `𝔪 = (ϖ)`, let `M ≃ ∏ l, R ⧸ 𝔪 ^ ν l` with `∑ j, μ j = ∑ l, ν l`, and let `P` be a
submodule containing `𝔪 M`, with `M ⧸ P` of length `#{j | 0 < μ j}`. Then `P` carries a Demazure
filtration of type `μ - 1` if and only if, for every `k`, the subspace `P ⧸ 𝔪 M` of `M ⧸ 𝔪 M` meets
the kernel of `ϖ ^ k : M ⧸ 𝔪 M → 𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M` in a subspace of dimension at least
`∑ j, min k (μ j - 1) + #{l | 0 < ν l} - ∑ l, min (k + 1) (ν l)`. -/
theorem nonempty_sub_one_iff_of_linearEquiv {κ' : Type*} [Fintype κ'] {ν : κ' → ℕ}
    (f : M ≃ₗ[R] ∀ l, R ⧸ maximalIdeal R ^ ν l) (hsum : ∑ j, μ j = ∑ l, ν l)
    (hlen : Module.length R (M ⧸ P) = #{j | 0 < μ j}) :
    Nonempty ((maximalIdeal R).DemazureFiltration (μ - 1) P) ↔
      ∀ k, ((∑ j, min k (μ j - 1) + #{l | 0 < ν l} : ℕ) : ℕ∞) ≤
        (∑ l, min (k + 1) (ν l) : ℕ) +
          Module.length R (↥(P ⊓ (maximalIdeal R ^ (k + 1) • (⊤ : Submodule R M)).comap
            (ϖ ^ k • LinearMap.id)) ⧸
              (maximalIdeal R • (⊤ : Submodule R M)).comap (Submodule.subtype _)) := by
  have hM : Module.length R M = (∑ j, μ j : ℕ) := by
    rw [f.length_eq, TauCeti.IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal, hsum]
  have h₁ : Module.length R (M ⧸ maximalIdeal R • (⊤ : Submodule R M)) = #{l | 0 < ν l} := by
    have h := TauCeti.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal_smul_top f 1
    rwa [pow_one, ← zero_add 1, sum_min_add_one, sum_eq_zero fun l _ ↦ Nat.zero_min _,
      zero_add] at h
  rw [nonempty_sub_one_iff_of_length_eq hϖ hP hM hlen]
  refine forall_congr' fun k ↦ ?_
  rw [h₁, TauCeti.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal_smul_top f]
  push_cast
  rfl

end DemazureFiltration

end Ideal
