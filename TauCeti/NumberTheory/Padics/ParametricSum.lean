/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicSum
public import TauCeti.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# P-adic summation with compact parameters

For continuous functions of a p-adic variable and a compact parameter, partial
summation is jointly continuous in the upper limit and the parameter. The
discrete reductions take values in discrete compact-open function spaces.
-/

public section

namespace PadicInt

open Topology

variable {p : ℕ} [Fact p.Prime] {M T : Type*} [AddCommGroup M] [TopologicalSpace M]
  [TopologicalSpace T] [CompactSpace T] [T2Space T]

theorem exists_continuous_sum_param_of_isClosedEmbedding
    {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
    [∀ i, DiscreteTopology (N i)] (q : ∀ i, M →+ N i)
    (hq : IsClosedEmbedding fun x i ↦ q i x)
    (he : ∀ i, ∃ e : ℕ, ∀ x : N i, p ^ e • x = 0)
    (f : C(ℤ_[p] × T, M)) :
    ∃ F : C(ℤ_[p] × T, M), ∀ (n : ℕ) t, F (n, t) = ∑ j ∈ Finset.range n, f (j, t) := by
  have hd (i) : ∃ F : C(ℤ_[p] × T, N i), ∀ (n : ℕ) t,
      F (n, t) = q i (∑ j ∈ Finset.range n, f (j, t)) := by
    let u : C(ℤ_[p] × T, N i) := ⟨_, (continuous_apply i).comp
      (hq.continuous.comp f.continuous)⟩
    obtain ⟨e, h⟩ := he i
    have h' (x : C(T, N i)) : p ^ e • x = 0 := by
      ext t
      exact h (x t)
    obtain ⟨S, hs, hS⟩ := exists_continuous_sum_discrete u.curry u.curry.continuous e h'
    refine ⟨(⟨S, hs⟩ : C(ℤ_[p], C(T, N i))).uncurry, fun n t ↦ ?_⟩
    change S n t = _
    rw [hS, map_sum, sum_apply]
    rfl
  choose F hF using hd
  let g (x : ℤ_[p] × T) (i : ι) := F i x
  have hg : Continuous g := continuous_pi fun i ↦ (F i).continuous
  have hr (x : ℤ_[p] × T) : g x ∈ Set.range (fun y i ↦ q i y) := by
    obtain ⟨x, t⟩ := x
    refine denseRange_natCast.induction_on x
      (hq.isClosed_range.preimage (hg.comp (continuous_id.prodMk (continuous_const
        (y := t))))) ?_
    intro n
    exact ⟨_, funext fun i ↦ (hF i n t).symm⟩
  choose S hS using hr
  refine ⟨⟨S, hq.isInducing.continuous_iff.mpr (hg.congr fun x ↦ (hS x).symm)⟩, fun n t ↦
    hq.injective ((hS (n, t)).trans (funext fun i ↦ hF i n t))⟩

variable {R : Type*} [CommRing R] [Module R M] {I : Ideal R} [IsAdicComplete I M]

/-- Continuous indefinite summation in the first variable with adic coefficients. -/
theorem exists_continuous_sum_param_adic
    (hM : ‹TopologicalSpace M› = I.adicModuleTopology M) (hI : I.FG) (hp : (p : R) ∈ I)
    (f : C(ℤ_[p] × T, M)) :
    ∃ F : C(ℤ_[p] × T, M), ∀ (n : ℕ) t, F (n, t) = ∑ j ∈ Finset.range n, f (j, t) := by
  let (n : ℕ) : TopologicalSpace (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⊥
  have (n : ℕ) : DiscreteTopology (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⟨rfl⟩
  refine exists_continuous_sum_param_of_isClosedEmbedding
    (fun n ↦ (I ^ n • (⊤ : Submodule R M)).mkQ.toAddMonoidHom) ?_ ?_ f
  · rw [hM]
    exact Ideal.isClosedEmbedding_mkQ_pow_smul_top hI
  intro n
  refine ⟨n, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := (I ^ n • (⊤ : Submodule R M)).mkQ_surjective x
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, ← map_smul,
    ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) (Submodule.mem_top : y ∈ ⊤)

/-- A jointly continuous primitive of the forward difference, normalized at one. -/
theorem exists_continuous_diff_param_adic [IsTopologicalAddGroup M] [T2Space M]
    (hM : ‹TopologicalSpace M› = I.adicModuleTopology M) (hI : I.FG) (hp : (p : R) ∈ I)
    (f : C(ℤ_[p] × T, M)) :
    ∃ F : C(ℤ_[p] × T, M), (∀ t, F (1, t) = 0) ∧
      ∀ x t, F (x + 1, t) = F (x, t) + f (x, t) := by
  obtain ⟨F, hF⟩ := exists_continuous_sum_param_adic hM hI hp f
  refine ⟨⟨fun x ↦ F x - F (1, x.2),
    F.continuous.sub (F.continuous.comp (continuous_const.prodMk continuous_snd))⟩,
    fun t ↦ sub_self _, fun x t ↦ ?_⟩
  have h := continuous_sum_succ (f := fun y ↦ f (y, t)) (F := fun y ↦ F (y, t))
    (f.continuous.comp (continuous_id.prodMk continuous_const))
    (F.continuous.comp (continuous_id.prodMk continuous_const)) (fun n ↦ hF n t) x
  change F (x + 1, t) - F (1, t) = F (x, t) - F (1, t) + f (x, t)
  rw [h, add_sub_right_comm]

end PadicInt
