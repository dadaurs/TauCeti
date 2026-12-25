/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.Filtration.AssociatedGraded
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Filtration.BaseChange

/-!
# Detecting the steps of an `I`-filtration after base change

Let `I` be an ideal of a commutative ring `A`, and let `M = N 0 ⊇ N 1 ⊇ ⋯` be an `I`-filtration of
an `A`-module `M` whose graded pieces are finite projective over `A ⧸ I`. Let `B i` be a family of
`A`-algebras such that `B i ⊗[A] I → B i ⊗[A] A` is injective, that is, `Tor₁^A(B i, A ⧸ I) = 0`,
and such that the rings `B i ⧸ I B i` together detect the elements of `A ⧸ I`: an element of `A`
whose image lies in `I B i` for all `i` lies in `I`. This file shows that `x : M` lies in `N j` if
and only if `1 ⊗ x` lies in the `B i`-span `N j B i ⊆ B i ⊗[A] M` of `N j` for all `i`.

So the steps of such a filtration are determined by their base changes to the `B i`. This compares
filtrations with different graded pieces: if a step of one filtration of `M` and a step of another
one have the same base change to every `B i`, they are equal. Neither the rings `B i` nor the
filtered module `M` are assumed to be flat.

## Main results

* `Ideal.Filtration.mem_N_iff_forall_one_tmul_mem_baseChange`: the steps are determined after base
  change to a family of algebras which detects the elements of `A ⧸ I`.
-/

public section

open Function TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.Filtration M)

/-- Let `g` be a linear map from `N j` to `A ⧸ I` that kills `N (j + 1)`. If `x ∈ N j` and `1 ⊗ x`
lies in the `B`-span of `N (j + 1)`, the image of `g x` in `B ⧸ I B` is zero. -/
private theorem one_tmul_apply_eq_zero {B : Type*} [CommRing B] [Algebra A B]
    (hI : Injective (I.subtype.lTensor B)) (h₀ : F.N 0 = ⊤) {j : ℕ}
    (hgr : ∀ k < j, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece k)) {x : M} (hx : x ∈ F.N j)
    (hxB : (1 : B) ⊗ₜ[A] x ∈ (F.N (j + 1)).baseChange B) (g : F.N j →ₗ[A] A ⧸ I)
    (hg : ∀ y : F.N j, (y : M) ∈ F.N (j + 1) → g y = 0) :
    (1 : B) ⊗ₜ[A] g ⟨x, hx⟩ = 0 := by
  -- `1 ⊗ x` comes from `B ⊗ N (j + 1)`, first in `B ⊗ M` and then in `B ⊗ N j`.
  obtain ⟨z, hz⟩ := hxB
  have hz' : (Submodule.inclusion (F.mono j)).lTensor B z = 1 ⊗ₜ ⟨x, hx⟩ := by
    refine F.lTensor_subtype_N_injective hI h₀ j hgr ?_
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.subtype_comp_inclusion,
      LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hz, LinearMap.baseChange_eq_lTensor]
  have hcomp : g ∘ₗ Submodule.inclusion (F.mono j) = 0 := LinearMap.ext fun y ↦ hg _ y.property
  rw [← LinearMap.lTensor_tmul, ← hz', ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- **The steps of a filtration are detected by base change.** Let `N` be an `I`-filtration with
`N 0 = M` and finite projective graded pieces, and let `B i` be `A`-algebras for which
`B i ⊗[A] I → B i ⊗[A] A` is injective. Suppose that an element of `A` whose image lies in `I B i`
for all `i` lies in `I`. Then `x ∈ N j` if and only if `1 ⊗ x` lies in the `B i`-span of `N j` for
all `i`. -/
theorem mem_N_iff_forall_one_tmul_mem_baseChange {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] (hI : ∀ i, Injective (I.subtype.lTensor (B i)))
    (hB : ∀ a : A, (∀ i, algebraMap A (B i) a ∈ I.map (algebraMap A (B i))) → a ∈ I)
    (h₀ : F.N 0 = ⊤) (j : ℕ)
    (hgr : ∀ k < j, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece k)) (x : M) :
    x ∈ F.N j ↔ ∀ i, (1 : B i) ⊗ₜ[A] x ∈ (F.N j).baseChange (B i) := by
  refine ⟨fun hx i ↦ Submodule.tmul_mem_baseChange_of_mem 1 hx, fun h ↦ ?_⟩
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    have hx : x ∈ F.N j := ih (fun k hk ↦ hgr k (hk.trans j.lt_succ_self)) fun i ↦ Submodule.baseChange_mono (B i) (F.mono j) (h i)
    have := hgr j j.lt_succ_self
    -- The class of `x` in the `j`-th graded piece vanishes, since every functional kills it.
    let e := TensorProduct.quotTensorEquivQuotSMul (F.GradedPiece j) I ≪≫ₗ
      Submodule.quotEquivOfEqBot _ (F.smul_top_gr_eq_bot j)
    let π : F.N j →ₗ[A] (A ⧸ I) ⊗[A] F.GradedPiece j :=
      TensorProduct.mk A (A ⧸ I) _ 1 ∘ₗ Submodule.mkQ _
    have hπ (y : F.N j) : π y = 0 ↔ (y : M) ∈ F.N (j + 1) := by
      rw [← F.gradedPiece_mk_eq_zero_iff, ← e.map_eq_zero_iff]
      simp [π, e]
    refine (hπ ⟨x, hx⟩).1 ((Module.forall_dual_apply_eq_zero_iff (A ⧸ I) _).1 fun f ↦ ?_)
    let g : F.N j →ₗ[A] A ⧸ I := f.restrictScalars A ∘ₗ π
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g ⟨x, hx⟩)
    refine ha.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (hB a fun i ↦ ?_))
    have h0 := F.one_tmul_apply_eq_zero (hI i) h₀ (fun k hk ↦ hgr k (hk.trans j.lt_succ_self)) hx (h i) g fun y hy ↦ by
      simp [g, (hπ y).2 hy]
    rw [← ha, ← (TensorProduct.tensorQuotEquivQuotSMul (B i) I).map_eq_zero_iff,
      TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, Submodule.Quotient.mk_eq_zero,
      Ideal.smul_top_eq_map, ← Algebra.algebraMap_eq_smul_one] at h0
    exact h0

end Ideal.Filtration
