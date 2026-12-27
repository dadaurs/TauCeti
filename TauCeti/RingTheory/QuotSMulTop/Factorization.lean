/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Reduction of a factorization of a scalar

Suppose that `g : N → M` is injective and `g ∘ f` is multiplication by `r` on `M`.
Modulo `r`, the image of `f` is the kernel of `g`. More precisely, `f` identifies the
cokernel of `g` with the kernel of its reduction if the other composite is also
multiplication by `r` and `f` is injective. This describes the two special-fibre
submodules for a linearized Frobenius and its integral divided inverse.
-/

public section

open scoped Pointwise

namespace QuotSMulTop

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {r : R} {f : M →ₗ[R] N} {g : N →ₗ[R] M}

/-- A factorization of multiplication by `r` with injective second map becomes exact
at the middle term after reduction modulo `r`. -/
theorem exact_map_of_comp_eq_smul (hg : Function.Injective g) (h : ∀ x, g (f x) = r • x) :
    Function.Exact (map r f) (map r g) := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [map_apply_mk, Submodule.Quotient.mk_eq_zero]
    intro hy
    obtain ⟨x, -, hx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    exact ⟨Submodule.Quotient.mk x, by rw [map_apply_mk, hg ((h x).trans hx)]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [map_apply_mk, map_apply_mk, h, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul x r ⊤ Submodule.mem_top

/-- In a factorization with injective first map, the kernel of that map followed by
reduction is the image of the other factor. -/
theorem ker_mkQ_comp_of_comp_eq_smul (hf : Function.Injective f) (h : ∀ y, f (g y) = r • y) :
    LinearMap.ker ((r • ⊤ : Submodule R N).mkQ ∘ₗ f) = LinearMap.range g := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨y, hf ((h y).trans hy)⟩
  · rintro ⟨y, rfl⟩
    rw [h]
    exact Submodule.smul_mem_pointwise_smul y r ⊤ Submodule.mem_top

/-- The image of the first factor followed by reduction is the kernel of the
reduced second factor. -/
theorem range_mkQ_comp_of_comp_eq_smul (hg : Function.Injective g) (h : ∀ x, g (f x) = r • x) :
    LinearMap.range ((r • ⊤ : Submodule R N).mkQ ∘ₗ f) = LinearMap.ker (map r g) := by
  rw [← map_comp_mkQ, LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ _),
    (exact_map_of_comp_eq_smul hg h).linearMap_ker_eq]

/-- For an injective matrix factorization, the cokernel of `g` identifies via `f`
with the kernel of `g` modulo the factored scalar. -/
noncomputable def quotientRangeEquivKerMap (hf : Function.Injective f)
    (hg : Function.Injective g) (hgf : ∀ x, g (f x) = r • x) (hfg : ∀ y, f (g y) = r • y) :
    (M ⧸ LinearMap.range g) ≃ₗ[R] LinearMap.ker (map r g) :=
  (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_of_comp_eq_smul hf hfg).symm).trans
    (((r • ⊤ : Submodule R N).mkQ ∘ₗ f).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (range_mkQ_comp_of_comp_eq_smul hg hgf)))

@[simp]
theorem quotientRangeEquivKerMap_apply_mk (hf : Function.Injective f)
    (hg : Function.Injective g) (hgf : ∀ x, g (f x) = r • x) (hfg : ∀ y, f (g y) = r • y) (x : M) :
    (quotientRangeEquivKerMap hf hg hgf hfg (Submodule.Quotient.mk x) : QuotSMulTop r N) =
      Submodule.Quotient.mk (f x) := by
  simp [quotientRangeEquivKerMap]

end QuotSMulTop
