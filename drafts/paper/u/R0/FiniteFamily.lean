/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.VCoverDescent

/-!
# Descent of elements along finite v-covering families of perfect rings

Let `A` be a perfect ring in which `p = 0`, let `A → B k` be finitely many homomorphisms to reduced
rings which are jointly a v-cover, that is, `A → ∏ k, B k` is a v-cover, and let `P` be a flat
`A`-module. Then `P` is the module of families `t k ∈ P ⊗[A] B k` whose members agree in the
modules `P ⊗[A] (B k ⊗[A] B l)`. For a single v-cover this is
`RingHom.IsVCover.lTensor_includeLeft_eq_lTensor_includeRight_iff`, and the statement is reduced to
this case by passing to the product.

## Main result

* `RingHom.IsVCover.existsUnique_forall_tmul_one_eq`: descent of elements of a flat module along a
  finite family which is jointly a v-cover.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

open TensorProduct

universe u

/-- **Descent of elements along a finite family which is jointly a v-cover.** Let `A` be a perfect
ring in which `p = 0`, `A → B k` a finite family of ring homomorphisms to reduced rings which is
jointly a v-cover, and `P` a flat `A`-module. Then a family of elements `t k` of `P ⊗[A] B k` such
that `t k` and `t l` agree in `P ⊗[A] (B k ⊗[A] B l)` for all `k` and `l` comes from a unique
element of `P`. -/
theorem RingHom.IsVCover.existsUnique_forall_tmul_one_eq (p : ℕ) [Fact p.Prime] {A : Type u}
    [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) {κ : Type} [_root_.Finite κ] {B : κ → Type u}
    [∀ k, CommRing (B k)] [∀ k, IsReduced (B k)] [∀ k, Algebra A (B k)]
    (hB : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) {P : Type*} [AddCommGroup P]
    [Module A P] [Module.Flat A P] (t : ∀ k, P ⊗[A] B k)
    (ht : ∀ k l, (Algebra.TensorProduct.includeLeft : B k →ₐ[A] B k ⊗[A] B l).toLinearMap.lTensor P
      (t k) = (Algebra.TensorProduct.includeRight : B l →ₐ[A] B k ⊗[A] B l).toLinearMap.lTensor P
        (t l)) :
    ∃! x : P, ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  classical
  have := Fintype.ofFinite κ
  have hB' : (algebraMap A (∀ k, B k)).IsVCover := hB
  have hone : (1 : ∀ k, B k) = ∑ k, Pi.single k 1 := (Finset.univ_sum_single 1).symm
  -- The element of `P ⊗[A] ∏ k, B k` with components `t k`.
  let y : P ⊗[A] (∀ k, B k) := ∑ k, (LinearMap.single A B k).lTensor P (t k)
  have hy (x : P) : x ⊗ₜ[A] (1 : ∀ k, B k) = y ↔ ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
    refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
    · have h' := congr((LinearMap.proj (R := A) (φ := B) k).lTensor P $h)
      rw [map_sum, Finset.sum_eq_single k (fun j _ hj ↦ by
        rw [← LinearMap.lTensor_comp_apply, LinearMap.proj_comp_single_ne _ _ _ _ hj.symm,
          LinearMap.lTensor_zero, LinearMap.zero_apply]) (by simp),
        ← LinearMap.lTensor_comp_apply, LinearMap.proj_comp_single_same, LinearMap.lTensor_id_apply]
        at h'
      simpa using h'
    · simp only [y, ← h, hone, TensorProduct.tmul_sum]
      rfl
  -- Both images of `y` are the sum over `k` and `l` of the common image of `t k` and `t l`.
  have hleft (k : κ) :
      (Algebra.TensorProduct.includeLeft : (∀ k, B k) →ₐ[A] _ ⊗[A] (∀ k, B k)).toLinearMap ∘ₗ
        LinearMap.single A B k =
      ∑ l, TensorProduct.map (LinearMap.single A B k) (LinearMap.single A B l) ∘ₗ
        (Algebra.TensorProduct.includeLeft : B k →ₐ[A] B k ⊗[A] B l).toLinearMap := by
    ext b
    simp [hone]
  have hright (l : κ) :
      (Algebra.TensorProduct.includeRight : (∀ k, B k) →ₐ[A] (∀ k, B k) ⊗[A] _).toLinearMap ∘ₗ
        LinearMap.single A B l =
      ∑ k, TensorProduct.map (LinearMap.single A B k) (LinearMap.single A B l) ∘ₗ
        (Algebra.TensorProduct.includeRight : B l →ₐ[A] B k ⊗[A] B l).toLinearMap := by
    ext b
    simp [hone]
  have hyy := (hB'.lTensor_includeLeft_eq_lTensor_includeRight_iff p P hA (y := y)).mp <| by
    simp only [y, map_sum, ← LinearMap.lTensor_comp_apply, hleft, hright, LinearMap.lTensor_sum]
    simp only [LinearMap.sum_apply, LinearMap.lTensor_comp_apply, ht]
    exact Finset.sum_comm
  obtain ⟨x, hx⟩ := hyy
  exact ⟨x, (hy x).mp hx, fun x' hx' ↦ hB'.injective_mk_flip_one_of_perfectRing p P
    (((hy x').mpr hx').trans hx.symm)⟩
