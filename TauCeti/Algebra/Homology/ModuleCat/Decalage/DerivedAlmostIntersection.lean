/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedAlmostExtension

/-!
# The complementary-factor intersection in modules

For a fixed ideal I and scalar f, consider the condition that the
intersection of all bM with f = b a and a ∈ I is exactly fM. We
propagate this condition through products, free modules, submodules
reflecting divisibility, and surjections whose kernel is contained in
a specified multiple of the source. These are the algebraic operations
in the proof of Bhatt–Morrow–Scholze, Lemma 9.13.
-/

public section

open scoped Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] {I : Ideal R} {f t : R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The intersection criterion in elementwise form. -/
lemma complementaryFactorInf_eq_smul_top_iff :
    complementaryFactorInf I f M = f • (⊤ : Submodule R M) ↔
      ∀ x : M, (∀ a : I, ∀ b : R, f = b * a → ∃ y : M, b • y = x) →
        ∃ y : M, f • y = x := by
  rw [le_antisymm_iff, and_iff_left smul_top_le_complementaryFactorInf]
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_complementaryFactorInf_iff,
    mem_smul_pointwise_iff_exists, mem_top, true_and]

/-- Maps reflecting divisibility by f pull back the criterion. -/
lemma complementaryFactorInf_eq_of_reflects_smul (u : M →ₗ[R] N)
    (hu : ∀ x : M, ∀ y : N, f • y = u x → ∃ z : M, f • z = x)
    (hN : complementaryFactorInf I f N = f • (⊤ : Submodule R N)) :
    complementaryFactorInf I f M = f • (⊤ : Submodule R M) := by
  refine complementaryFactorInf_eq_smul_top_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := complementaryFactorInf_eq_smul_top_iff.mp hN (u x) (by
    intro a b he
    obtain ⟨v, hv⟩ := hx a b he
    exact ⟨u v, (u.map_smul _ _).symm.trans (congrArg u hv)⟩)
  exact hu x y hy

/-- Transport of the intersection along an isomorphism. -/
lemma complementaryFactorInf_eq_of_equiv (e : M ≃ₗ[R] N)
    (hN : complementaryFactorInf I f N = f • (⊤ : Submodule R N)) :
    complementaryFactorInf I f M = f • (⊤ : Submodule R M) := by
  refine complementaryFactorInf_eq_of_reflects_smul e.toLinearMap (fun x y h ↦ ?_) hN
  exact ⟨e.symm y, by rw [← map_smul, h]; exact e.symm_apply_apply x⟩

/-- If t divides f and a quotient has kernel contained in tM, it suffices to
test the intersection at t on M. This also applies when the quotient is
itself annihilated by t. -/
lemma complementaryFactorInf_eq_of_surjective (u : M →ₗ[R] N) (hu : Function.Surjective u)
    (ht : t ∣ f) (hk : LinearMap.ker u ≤ t • (⊤ : Submodule R M))
    (hM : complementaryFactorInf I t M = t • (⊤ : Submodule R M))
    (hf : t = f ∨ ∀ y : N, t • y = 0) :
    complementaryFactorInf I f N = f • (⊤ : Submodule R N) := by
  obtain ⟨d, hd⟩ := ht
  refine complementaryFactorInf_eq_smul_top_iff.mpr fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hu y
  have hx : x ∈ complementaryFactorInf I t M := by
    refine mem_complementaryFactorInf_iff.mpr fun a b he ↦ ?_
    obtain ⟨z, hz⟩ := hy a (b * d) (by rw [hd, he, mul_right_comm])
    obtain ⟨w, rfl⟩ := hu z
    have hw : x - (b * d) • w ∈ LinearMap.ker u := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hz, sub_self]
    obtain ⟨v, _, hv⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (hk hw)
    refine ⟨a.val • v + d • w, ?_⟩
    rw [smul_add, smul_smul, ← he, smul_smul, hv, sub_add_cancel]
  rw [hM] at hx
  obtain ⟨v, _, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_smul]
  rcases hf with rfl | hf
  · exact ⟨u v, rfl⟩
  · exact ⟨0, by rw [smul_zero, hf]⟩

/-- The criterion holds for a quotient by any divisor t of f for which
the source already satisfies the criterion at t. -/
lemma complementaryFactorInf_eq_quotient (ht : t ∣ f)
    (hM : complementaryFactorInf I t M = t • (⊤ : Submodule R M)) :
    complementaryFactorInf I f (M ⧸ t • (⊤ : Submodule R M)) =
      f • (⊤ : Submodule R (M ⧸ t • (⊤ : Submodule R M))) := by
  let K := t • (⊤ : Submodule R M)
  refine complementaryFactorInf_eq_of_surjective K.mkQ K.mkQ_surjective ht
    (le_of_eq (ker_mkQ _)) hM (Or.inr ?_)
  intro y
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective K y
  rw [← Quotient.mk_smul, Quotient.mk_eq_zero]
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, mem_top, rfl⟩

/-- Products of modules satisfying the criterion satisfy it as well. -/
lemma complementaryFactorInf_eq_pi {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (h : ∀ i, complementaryFactorInf I f (P i) = f • (⊤ : Submodule R (P i))) :
    complementaryFactorInf I f (∀ i, P i) = f • (⊤ : Submodule R (∀ i, P i)) := by
  refine complementaryFactorInf_eq_smul_top_iff.mpr fun x hx ↦ ?_
  have hxi (i : ι) : ∃ y : P i, f • y = x i := by
    refine complementaryFactorInf_eq_smul_top_iff.mp (h i) (x i) fun a b he ↦ ?_
    obtain ⟨y, hy⟩ := hx a b he
    exact ⟨y i, congrFun hy i⟩
  choose y hy using hxi
  exact ⟨y, funext hy⟩

/-- The scalar criterion implies the corresponding assertion for a free
module, without a finite generation assumption. -/
lemma complementaryFactorInf_eq_free [Module.Free R M]
    (h : complementaryFactorInf I f R = f • (⊤ : Submodule R R)) :
    complementaryFactorInf I f M = f • (⊤ : Submodule R M) := by
  classical
  let e := Module.Free.chooseBasis R M
  refine complementaryFactorInf_eq_smul_top_iff.mpr fun x hx ↦ ?_
  have hxi (i) : ∃ y : R, f • y = e.repr x i := by
    refine complementaryFactorInf_eq_smul_top_iff.mp h _ fun a b he ↦ ?_
    obtain ⟨y, rfl⟩ := hx a b he
    exact ⟨e.repr y i, by rw [map_smul, smul_apply]⟩
  choose y hy using hxi
  refine ⟨∑ i ∈ (e.repr x).support, y i • e i, ?_⟩
  simp only [Finset.smul_sum, smul_smul, smul_eq_mul] at hy ⊢
  simp_rw [hy]
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using e.linearCombination_repr x

end Submodule
