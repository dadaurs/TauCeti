/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Factoring semilinear maps through a surjective one

Let `f : M → N` be a surjective map which is semilinear over a surjective ring homomorphism
`R → S`. A semilinear map `g` on `M` which vanishes on the kernel of `f` factors through `f`. Two
surjections with the same kernel have isomorphic targets. For linear maps the first statement is
`LinearMap.liftOfSurjective`.

The case of interest is a module `M` over `R` and its quotients which are modules over a quotient
`S` of `R`, for instance the quotients of a lattice over Witt vectors which are killed by `p`.

## Main results

* `LinearMap.exists_apply_apply_eq_of_ker_le`: the factorization.
* `LinearMap.exists_linearEquiv_apply_eq_of_ker_eq`: the isomorphism between two targets.
-/

public section

namespace LinearMap

variable {R S M N P : Type*} [Semiring R] [Semiring S] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module S N] {σ : R →+* S} [RingHomSurjective σ]

/-- **Factorization through a surjective semilinear map.** Let `f : M → N` be surjective and
semilinear over a surjective ring homomorphism `σ`. A semilinear map `g` which vanishes on the
kernel of `f` is of the form `l ∘ f`. -/
theorem exists_apply_apply_eq_of_ker_le {T : Type*} [Semiring T] [Module T P] {τ : S →+* T}
    {υ : R →+* T} [RingHomCompTriple σ τ υ] {f : M →ₛₗ[σ] N} (hf : Function.Surjective f)
    {g : M →ₛₗ[υ] P} (h : ker f ≤ ker g) : ∃ l : N →ₛₗ[τ] P, ∀ x, l (f x) = g x := by
  have key {x y : M} (hxy : f x = f y) : g x = g y := by
    have : x - y ∈ ker g := h (by rw [mem_ker, map_sub, hxy, sub_self])
    rwa [mem_ker, map_sub, sub_eq_zero] at this
  let s := Function.surjInv hf
  have hs := Function.surjInv_eq hf
  refine ⟨{ toFun y := g (s y), map_add' y z := ?_, map_smul' a y := ?_ }, fun x ↦ key (hs _)⟩
  · rw [← map_add]
    exact key (by rw [map_add, hs, hs, hs])
  · obtain ⟨b, rfl⟩ := σ.surjective a
    rw [RingHomCompTriple.comp_apply, ← map_smulₛₗ]
    exact key (by rw [map_smulₛₗ, hs, hs])

/-- **Surjections with the same kernel have isomorphic targets**, for maps `f : M → N` and
`g : M → P` which are semilinear over the same surjective ring homomorphism. -/
theorem exists_linearEquiv_apply_eq_of_ker_eq [Module S P] {f : M →ₛₗ[σ] N}
    (hf : Function.Surjective f) {g : M →ₛₗ[σ] P} (hg : Function.Surjective g)
    (h : ker f = ker g) : ∃ e : N ≃ₗ[S] P, ∀ x, e (f x) = g x := by
  obtain ⟨l, hl⟩ := exists_apply_apply_eq_of_ker_le (τ := .id S) hf h.le
  obtain ⟨l', hl'⟩ := exists_apply_apply_eq_of_ker_le (τ := .id S) hg h.ge
  exact ⟨.ofLinearMap l l' (ext <| hg.forall.mpr fun x ↦ by simp [hl, hl'])
    (ext <| hf.forall.mpr fun x ↦ by simp [hl, hl']), hl⟩

end LinearMap

open LinearMap in
#check @LinearMap.liftOfSurjective
