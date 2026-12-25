/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic

-- The filtration of `c 0 ⧸ c h` given by a chain `c` is private there. The public bijection between
-- chains and filtrations needs `π` to be invertible in `K`, which plays no role here.
import all TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic
import TauCeti.RingTheory.Filtration.Demazure.Principal

/-!
# Demazure chains of exact type

Let `π` be an element of a commutative ring `B` and `K` a commutative `B`-algebra. Let
`c 0 ⊇ c 1 ⊇ ⋯` be a Demazure chain of type `μ` of lattices in a `K`-module
(`TauCeti.ProjectiveLattice.IsDemazureChain`), with last lattice `c h`, where `h = sup μ`. This file
is about the chains for which the module `c 0 ⧸ c h` is `∏ j, B ⧸ (π) ^ μ j`. If `B` is a discrete
valuation ring with uniformizer `π`, the type of `c 0 ⧸ c h` is at most `μ` in the dominance order
for every chain, and these are the chains for which it is `μ`.

Such a chain is determined by its first and last lattices. Over a discrete valuation ring, these are
the chains for which every map `c 0 → c i ⧸ c (i + 1)`, `x ↦ π ^ i x`, is surjective. Bhatt and
Scholze use the maps `x ↦ π ^ i x` for the Witt vectors `B = W(k)` of a perfect field `k` and
`π = p`: they give sections of line bundles on the Demazure resolution that generate them over the
locus of exact type, where the resolution is an isomorphism.

## Main results

* `TauCeti.ProjectiveLattice.IsDemazureChain.pow_smul_mem`: `π ^ i` carries `c 0` into `c i`.
* `TauCeti.ProjectiveLattice.IsDemazureChain.eq_of_nonempty_linearEquiv`: a chain for which
  `c 0 ⧸ c h` is `∏ j, B ⧸ (π) ^ μ j` is determined by its first and last lattices.
* `TauCeti.ProjectiveLattice.IsDemazureChain.nonempty_linearEquiv_iff`: over a discrete valuation
  ring, `c 0 ⧸ c h` is `∏ j, B ⧸ (π) ^ μ j` exactly when multiplication by `π ^ i` from `c 0` to
  `c i ⧸ c (i + 1)` is surjective for all `i`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 7.13, Remark 8.5 and Lemma 8.9 (ii).
-/

public section

open Finset

namespace TauCeti.ProjectiveLattice.IsDemazureChain

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {κ : Type*} [Fintype κ] {π : B} {μ : κ → ℕ} {c c' : ℕ → ProjectiveLattice B K V}

/-- Multiplication by `π ^ i` carries the first lattice of a Demazure chain into the `i`-th one. -/
theorem pow_smul_mem (hc : IsDemazureChain π μ c) {x : V} (hx : x ∈ c 0) (i : ℕ) :
    π ^ i • x ∈ c i := by
  induction i with
  | zero => simpa using hx
  | succ i ih => simpa [pow_succ', mul_smul] using (hc i).smul_mem _ ih

/-- If multiplication by `π ^ i` from `c 0` to `c i ⧸ c (i + 1)` is surjective for all `i`, then it
is surjective from `c 0` to `c i ⧸ c (i + k)`. -/
private theorem exists_sub_pow_smul_mem_add
    (h : ∀ i, ∀ x ∈ c i, ∃ y ∈ c 0, x - π ^ i • y ∈ c (i + 1)) (k : ℕ) {i : ℕ} {x : V}
    (hx : x ∈ c i) : ∃ y ∈ c 0, x - π ^ i • y ∈ c (i + k) := by
  induction k with
  | zero => exact ⟨0, zero_mem _, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨y, hy, hxy⟩ := ih
    obtain ⟨z, hz, hxz⟩ := h _ _ hxy
    refine ⟨y + π ^ k • z, add_mem hy (SMulMemClass.smul_mem _ hz), ?_⟩
    rwa [smul_add, smul_smul, ← pow_add, ← sub_sub]

/-- The class of `x ∈ c 0` in `c 0 ⧸ Λ` lies in `π ^ i (c 0 ⧸ Λ)` exactly when `x` is the sum of an
element of `π ^ i c 0` and one of `Λ`. -/
private theorem mk_mem_span_pow_smul_top_iff {Λ₀ Λ : ProjectiveLattice B K V} (i : ℕ)
    (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ Ideal.span {π} ^ i • (⊤ : Submodule B _) ↔
      ∃ y ∈ Λ₀, x - π ^ i • y ∈ Λ := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [(Submodule.Quotient.mk_surjective _).exists, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, ← neg_mem_iff (x := (x : V) - _)]

/-- If `c 0 ⧸ c h` is `∏ j, B ⧸ (π) ^ μ j`, where `h = sup μ`, then `c i = π ^ i c 0 + c h`. -/
private theorem exists_sub_pow_smul_mem_of_nonempty_linearEquiv (hc : IsDemazureChain π μ c)
    (hμ : Nonempty (RelQuotient (c 0) (c (univ.sup μ)) ≃ₗ[B] ∀ j, B ⧸ Ideal.span {π} ^ μ j))
    {i : ℕ} {x : V} (hx : x ∈ c i) : ∃ y ∈ c 0, x - π ^ i • y ∈ c (univ.sup μ) := by
  -- The filtration of `c 0 ⧸ c h` given by `c` is the `π`-adic one.
  have hx₀ := hc.antitone i.zero_le hx
  rw [← mk_mem_span_pow_smul_top_iff i ⟨x, hx₀⟩,
    ← (toDemazureFiltration hc rfl rfl).N_eq_span_singleton_pow_smul_top hμ.some i]
  exact (mk_mem_toDemazureFiltration_N_iff hc rfl rfl i ⟨x, hx₀⟩).mpr hx

/-- **Chains of exact type are unique.** Let `c` and `c'` be Demazure chains of type `μ` for `π`
with the same first and the same last lattice `c h`, `h = sup μ`. If `c 0 ⧸ c h` is
`∏ j, B ⧸ (π) ^ μ j`, then `c = c'`. Here `B` is any commutative ring and `π` any element of it. -/
theorem eq_of_nonempty_linearEquiv (hc : IsDemazureChain π μ c) (hc' : IsDemazureChain π μ c')
    (h₀ : c 0 = c' 0) (h : c (univ.sup μ) = c' (univ.sup μ))
    (hμ : Nonempty (RelQuotient (c 0) (c (univ.sup μ)) ≃ₗ[B] ∀ j, B ⧸ Ideal.span {π} ^ μ j)) :
    c = c' := by
  -- It suffices that `c i = π ^ i c 0 + c h` is contained in `c' i`.
  have key {c c' : ℕ → ProjectiveLattice B K V} (hc : IsDemazureChain π μ c)
      (hc' : IsDemazureChain π μ c') (h₀ : c 0 = c' 0) (h : c (univ.sup μ) = c' (univ.sup μ))
      (hμ : Nonempty (RelQuotient (c 0) (c (univ.sup μ)) ≃ₗ[B] ∀ j, B ⧸ Ideal.span {π} ^ μ j))
      (i : ℕ) : c i ≤ c' i := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := hc.exists_sub_pow_smul_mem_of_nonempty_linearEquiv hμ hx
    exact sub_add_cancel x _ ▸
      add_mem (hc'.apply_sup_le i (h ▸ hxy)) (hc'.pow_smul_mem (h₀.le hy) i)
  exact funext fun i ↦ le_antisymm (key hc hc' h₀ h hμ i)
    (key hc' hc h₀.symm h.symm (by rwa [← h, ← h₀]) i)

/-- **Chains of exact type.** Let `c` be a Demazure chain of type `μ` over a discrete valuation ring
with uniformizer `π`, and `h = sup μ`. The module `c 0 ⧸ c h` is `∏ j, B ⧸ (π) ^ μ j` exactly when
multiplication by `π ^ i` from `c 0` to `c i ⧸ c (i + 1)` is surjective for every `i`. -/
theorem nonempty_linearEquiv_iff [IsDomain B] [IsDiscreteValuationRing B]
    (hc : IsDemazureChain π μ c) (hπ : Irreducible π) :
    Nonempty (RelQuotient (c 0) (c (univ.sup μ)) ≃ₗ[B] ∀ j, B ⧸ Ideal.span {π} ^ μ j) ↔
      ∀ i, ∀ x ∈ c i, ∃ y ∈ c 0, x - π ^ i • y ∈ c (i + 1) := by
  refine ⟨fun hμ i x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hc.exists_sub_pow_smul_mem_of_nonempty_linearEquiv hμ hx
    exact ⟨y, hy, hc.apply_sup_le _ hxy⟩
  · -- The filtration of `c 0 ⧸ c h` given by `c` is the `π`-adic one.
    have hF : ∃ F : (Ideal.span {π}).DemazureFiltration μ (RelQuotient (c 0) (c (univ.sup μ))),
        ∀ i, F.N i = Ideal.span {π} ^ i • ⊤ := by
      refine ⟨toDemazureFiltration hc rfl rfl, fun i ↦
        le_antisymm (fun z hz ↦ ?_) (Ideal.DemazureFiltration.pow_smul_top_le _ i)⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨y, hy, hxy⟩ := exists_sub_pow_smul_mem_add h (univ.sup μ)
        ((mk_mem_toDemazureFiltration_N_iff hc rfl rfl i x).mp hz)
      exact (mk_mem_span_pow_smul_top_iff i x).mpr
        ⟨y, hy, hc.antitone (Nat.le_add_left _ i) hxy⟩
    rw [← hπ.maximalIdeal_eq] at hF ⊢
    exact Ideal.DemazureFiltration.exists_forall_N_eq_maximalIdeal_pow_smul_top_iff.mp hF

end TauCeti.ProjectiveLattice.IsDemazureChain
