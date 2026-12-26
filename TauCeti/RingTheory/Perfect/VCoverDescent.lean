/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.RingTheory.Flat.Amitsur.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.RingHom.VCover.Equalizer

/-!
# Morphisms to flat modules descend along v-covers of perfect rings

Let `A` be a perfect ring and `A →+* B` a v-cover with `B` reduced. Then `A` is the equalizer of the
two coprojections `B ⇉ B ⊗[A] B`: this is `RingHom.IsVCover.injective` and
`RingHom.IsVCover.isEffective_of_perfectRing`. The same holds after tensoring with a flat `A`-module
`P`: the sequence `0 → P → P ⊗[A] B → P ⊗[A] (B ⊗[A] B)` is exact, so an `A`-linear map
`Q → P ⊗[A] B` equalized by the two coprojections factors uniquely through `P`. This is descent of
morphisms of vector bundles along a v-cover of perfect rings; no flatness of `B` over `A` is
assumed.

Here `A` is perfect if `x ↦ x ^ p` is bijective on `A`. The condition `p = 0` in `A` is not needed.

## Main results

Throughout `h : (algebraMap A B).IsVCover`, the ring `A` is perfect and `P` is a flat `A`-module.
The ring `B` is reduced except in the statement on injectivity.

* `RingHom.IsVCover.injective_mk_flip_one_of_perfectRing` and
  `RingHom.IsVCover.exact_mk_flip_one_lTensor_includeLeftSubRight`: the sequence
  `0 → P → P ⊗[A] B → P ⊗[A] (B ⊗[A] B)` is exact.
* `RingHom.IsVCover.exact_mk_one_amitsur_d₀_of_perfectRing`: the same exactness for the Amitsur
  sequence `P → B ⊗[A] P → B ⊗[A] (B ⊗[A] P)`, the form in which faithfully flat descent is stated
  (`Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one`).
* `RingHom.IsVCover.existsUnique_mk_flip_one_comp_eq`: a linear map `Q → P ⊗[A] B` equalized by
  the two coprojections factors uniquely through `P → P ⊗[A] B`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

universe u

open TensorProduct

namespace RingHom.IsVCover

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime]
  [PerfectRing A p] [IsReduced B]

variable (P : Type*) [AddCommGroup P] [Module A P] [Module.Flat A P]

include p

omit [IsReduced B] in
/-- Let `A` be a perfect ring, `A →+* B` a v-cover and `P` a flat `A`-module. Then
`x ↦ x ⊗ 1 : P → P ⊗[A] B` is injective. -/
theorem injective_mk_flip_one_of_perfectRing (h : (algebraMap A B).IsVCover) :
    Function.Injective ((TensorProduct.mk A P B).flip 1) := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := P) (Algebra.linearMap A B)
    (have := TauCeti.isReduced_of_perfectRing A p; h.injective)
  intro x y hxy
  exact (TensorProduct.rid A P).symm.injective (hinj (by simpa using hxy))

/-- Let `A` be a perfect ring, `A →+* B` a v-cover with `B` reduced, and `P` a flat `A`-module. Then
the sequence `P → P ⊗[A] B → P ⊗[A] (B ⊗[A] B)`, with maps `x ↦ x ⊗ 1` and
`x ⊗ b ↦ x ⊗ (b ⊗ 1 - 1 ⊗ b)`, is exact. -/
theorem exact_mk_flip_one_lTensor_includeLeftSubRight (h : (algebraMap A B).IsVCover) :
    Function.Exact ((TensorProduct.mk A P B).flip 1)
      ((Algebra.TensorProduct.includeLeftSubRight A B).lTensor P) := fun y ↦
  (Module.Flat.lTensor_exact P (h.isEffective_of_perfectRing p (Fact.out : p.Prime).ne_one) y).trans
    ⟨fun ⟨x, hx⟩ ↦ ⟨TensorProduct.rid A P x, by
      obtain ⟨x, rfl⟩ := (TensorProduct.rid A P).symm.surjective x
      simpa using hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x ⊗ₜ 1, by simpa using hx⟩⟩

/-- Let `A` be a perfect ring, `A →+* B` a v-cover with `B` reduced, and `P` a flat `A`-module. Then
the Amitsur sequence `P → B ⊗[A] P → B ⊗[A] (B ⊗[A] P)`, with maps `x ↦ 1 ⊗ x` and
`b ⊗ x ↦ b ⊗ (1 ⊗ x) - 1 ⊗ (b ⊗ x)`, is exact. This is
`RingHom.IsVCover.exact_mk_flip_one_lTensor_includeLeftSubRight` with the tensor factors reordered,
in the form of `Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one`. -/
theorem exact_mk_one_amitsur_d₀_of_perfectRing (h : (algebraMap A B).IsVCover) :
    Function.Exact (TensorProduct.mk A B P 1) (TauCeti.Amitsur.d₀ B P) := by
  refine LinearMap.exact_of_comp_of_mem_range (TauCeti.Amitsur.d₀_comp_mk_one B P) fun y hy ↦ ?_
  -- `θ` reorders `B ⊗ (B ⊗ P)` as `P ⊗ (B ⊗ B)`.
  let θ : B ⊗[A] (B ⊗[A] P) ≃ₗ[A] P ⊗[A] (B ⊗[A] B) :=
    (TensorProduct.assoc A B B P).symm ≪≫ₗ TensorProduct.comm A (B ⊗[A] B) P
  have hθ : θ.toLinearMap ∘ₗ TauCeti.Amitsur.d₀ B P =
      (Algebra.TensorProduct.includeLeftSubRight A B).lTensor P ∘ₗ
        (TensorProduct.comm A B P).toLinearMap :=
    TensorProduct.ext' fun b x ↦ by
      simp [θ, tmul_sub, Algebra.TensorProduct.includeLeftSubRight_apply]
  obtain ⟨x, hx⟩ := (h.exact_mk_flip_one_lTensor_includeLeftSubRight p P _).1
    (congr($hθ y).symm.trans (congrArg θ hy |>.trans (map_zero θ)))
  exact ⟨x, (TensorProduct.comm A B P).injective hx⟩

/-- Let `A` be a perfect ring, `A →+* B` a v-cover with `B` reduced, and `P` a flat `A`-module. An
element of `P ⊗[A] B` has the same image under the two coprojections `P ⊗[A] B ⇉ P ⊗[A] (B ⊗[A] B)`
exactly when it is of the form `x ⊗ 1`. -/
theorem lTensor_includeLeft_eq_lTensor_includeRight_iff (h : (algebraMap A B).IsVCover)
    {y : P ⊗[A] B} :
    (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P y =
        (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P y ↔
      ∃ x : P, x ⊗ₜ[A] (1 : B) = y := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.lTensor_sub]
  exact h.exact_mk_flip_one_lTensor_includeLeftSubRight p P y

/-- Let `A` be a perfect ring, `A →+* B` a v-cover with `B` reduced, and `P` a flat `A`-module. An
`A`-linear map `g : Q → P ⊗[A] B` that is equalized by the two coprojections
`P ⊗[A] B ⇉ P ⊗[A] (B ⊗[A] B)` factors uniquely through `x ↦ x ⊗ 1 : P → P ⊗[A] B`. -/
theorem existsUnique_mk_flip_one_comp_eq (h : (algebraMap A B).IsVCover)
    {Q : Type*} [AddCommMonoid Q] [Module A Q] (g : Q →ₗ[A] P ⊗[A] B)
    (hg : (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P ∘ₗ g =
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P ∘ₗ g) :
    ∃! f : Q →ₗ[A] P, (TensorProduct.mk A P B).flip 1 ∘ₗ f = g := by
  have hinj := h.injective_mk_flip_one_of_perfectRing p P
  have hrange (q : Q) : g q ∈ LinearMap.range ((TensorProduct.mk A P B).flip 1) :=
    (h.lTensor_includeLeft_eq_lTensor_includeRight_iff p P).1 congr($hg q)
  refine ⟨g.codRestrictOfInjective _ hinj hrange,
    LinearMap.ext (g.codRestrictOfInjective_comp_apply _ hinj hrange),
    fun f hf ↦ LinearMap.ext fun q ↦ hinj ?_⟩
  exact congr($hf q).trans (g.codRestrictOfInjective_comp_apply _ hinj hrange q).symm

end RingHom.IsVCover
