/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.DiscreteSum

/-!
# Continuous p-adic summation in closed subgroups of products

Continuous partial sums in discrete quotients lift uniquely to a closed
subgroup. The quotients may be infinite and their exponents may vary.
-/

public section

namespace PadicInt

open Topology

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [TopologicalSpace M]

theorem exists_continuous_sum_of_isClosedEmbedding
    {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
    [∀ i, DiscreteTopology (N i)] (q : ∀ i, M →+ N i)
    (hq : IsClosedEmbedding fun x i ↦ q i x)
    (he : ∀ i, ∃ e : ℕ, ∀ x : N i, p ^ e • x = 0)
    (f : ℤ_[p] → M) (hf : Continuous f) :
    ∃ F : ℤ_[p] → M, Continuous F ∧ ∀ n : ℕ, F n = ∑ i ∈ Finset.range n, f i := by
  have hd (i) := exists_continuous_sum_discrete (fun x ↦ q i (f x))
    ((continuous_apply i).comp (hq.continuous.comp hf)) (he i).choose (he i).choose_spec
  choose F hF hsum using hd
  let g (x : ℤ_[p]) (i : ι) := F i x
  have hg : Continuous g := continuous_pi hF
  have hn (n : ℕ) : (fun i ↦ q i (∑ j ∈ Finset.range n, f j)) = g n := by
    funext i
    rw [map_sum]
    exact (hsum i n).symm
  have hr (x : ℤ_[p]) : g x ∈ Set.range (fun y i ↦ q i y) :=
    denseRange_natCast.induction_on x (hq.isClosed_range.preimage hg)
      (fun n ↦ ⟨_, hn n⟩)
  choose S hS using hr
  refine ⟨S, hq.isInducing.continuous_iff.mpr (hg.congr ?_),
    fun n ↦ hq.injective ((hS n).trans (hn n).symm)⟩
  exact fun x ↦ (hS x).symm

variable [T2Space M] [ContinuousAdd M]

/-- A continuous extension of partial sums solves the forward difference equation. -/
theorem continuous_sum_succ {f F : ℤ_[p] → M} (hf : Continuous f) (hF : Continuous F)
    (hs : ∀ n : ℕ, F n = ∑ i ∈ Finset.range n, f i) (x : ℤ_[p]) :
    F (x + 1) = F x + f x := by
  refine congrFun (denseRange_natCast.equalizer (hF.comp (continuous_id.add continuous_const))
    (hF.add hf) ?_) x
  funext n
  change F ((n : ℤ_[p]) + 1) = F n + f n
  rw [← Nat.cast_succ, hs, hs, Finset.sum_range_succ]

end PadicInt
