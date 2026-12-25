/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.LinearAlgebra.TensorProduct.Pi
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

/-- Elements of `P ⊗[A] ((∏ k, B k) ⊗[A] ∏ k, B k)`, for a finite family of modules `B k`, are
determined by their components in the modules `P ⊗[A] (B k ⊗[A] B l)`. -/
private theorem eq_of_forall_lTensor_map_proj_eq {A κ P : Type*} [CommSemiring A] [_root_.Finite κ]
    {B : κ → Type*} [∀ k, AddCommMonoid (B k)] [∀ k, Module A (B k)] [AddCommMonoid P] [Module A P]
    {z w : P ⊗[A] ((∀ k, B k) ⊗[A] ∀ k, B k)}
    (h : ∀ k l, (map (LinearMap.proj (R := A) (φ := B) k) (LinearMap.proj l)).lTensor P z =
      (map (LinearMap.proj (R := A) (φ := B) k) (LinearMap.proj l)).lTensor P w) : z = w := by
  classical
  have := Fintype.ofFinite κ
  have hid : ∑ k, ∑ l, map (LinearMap.single A B k) (LinearMap.single A B l) ∘ₗ
      map (LinearMap.proj k) (LinearMap.proj l) = LinearMap.id := by
    ext a b
    simp [← tmul_sum, ← sum_tmul, Finset.univ_sum_single]
  rw [← LinearMap.lTensor_id_apply P _ z, ← LinearMap.lTensor_id_apply P _ w, ← hid]
  simp only [LinearMap.lTensor_sum, LinearMap.sum_apply, LinearMap.lTensor_comp_apply, h]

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
  obtain ⟨y, rfl⟩ := (piRight A A P B).surjective t
  have hy (x : P) : x ⊗ₜ[A] (1 : ∀ k, B k) = y ↔ ∀ k, x ⊗ₜ[A] (1 : B k) = piRight A A P B y k := by
    rw [← (piRight A A P B).injective.eq_iff, funext_iff]
    simp
  have hproj (k : κ) : piRight A A P B y k = (LinearMap.proj (R := A) (φ := B) k).lTensor P y := by
    have h : LinearMap.proj k ∘ₗ (piRight A A P B).toLinearMap =
        (LinearMap.proj (R := A) (φ := B) k).lTensor P := by
      ext
      simp
    exact congr($h y)
  obtain ⟨x, hx⟩ := (hB'.lTensor_includeLeft_eq_lTensor_includeRight_iff p P hA (y := y)).mp <|
    eq_of_forall_lTensor_map_proj_eq fun k l ↦ by
      have h := ht k l
      simp only [hproj, ← LinearMap.lTensor_comp_apply] at h ⊢
      convert h using 3 <;> ext <;> simp
  exact ⟨x, (hy x).mp hx, fun x' hx' ↦ hB'.injective_mk_flip_one_of_perfectRing p P
    (((hy x').mpr hx').trans hx.symm)⟩
