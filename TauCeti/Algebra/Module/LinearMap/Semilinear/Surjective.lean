/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Factoring semilinear maps through a surjective one

Let `f : M → N` be a surjective map which is semilinear over a surjective ring homomorphism
`R → S`. A semilinear map `g` on `M` which vanishes on the kernel of `f` factors through `f`. Two
surjections with the same kernel have isomorphic targets, also when these are modules over two
different, isomorphic rings.

For linear maps over one ring the first statement is `LinearMap.liftOfSurjective`, and the second is
`LinearMap.equivOfSurjectiveOfKerEq`, which needs no subtraction on `M`.

The case of interest is a module `M` over `R` and its quotients which are modules over a quotient
`S` of `R`, for instance the quotients of a lattice over Witt vectors which are killed by `p`.

## Main results

* `LinearMap.exists_apply_apply_eq_of_ker_le`: the factorization.
* `LinearMap.exists_linearEquiv_apply_eq_of_ker_eq`: the isomorphism between two targets,
  semilinear over an isomorphism between their rings.
-/

public section

namespace LinearMap

variable {R S T M N P : Type*} [Semiring R] [Semiring S] [Semiring T]
  [AddCommGroup M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module S N] [Module T P]
  {σ : R →+* S} [RingHomSurjective σ] {τ : S →+* T} {υ : R →+* T} [RingHomCompTriple σ τ υ]

/-- **Factorization through a surjective semilinear map.** Let `f : M → N` be surjective and
semilinear over a surjective ring homomorphism `σ`. A semilinear map `g` which vanishes on the
kernel of `f` is of the form `l ∘ f`. -/
theorem exists_apply_apply_eq_of_ker_le {f : M →ₛₗ[σ] N} (hf : Function.Surjective f)
    {g : M →ₛₗ[υ] P} (h : ker f ≤ ker g) : ∃ l : N →ₛₗ[τ] P, ∀ x, l (f x) = g x := by
  have key {x y : M} (hxy : f x = f y) : g x = g y :=
    g.sub_mem_ker_iff_eq.mp (h (f.sub_mem_ker_iff_eq.mpr hxy))
  let s := Function.surjInv hf
  have hs := Function.surjInv_eq hf
  refine ⟨{ toFun y := g (s y), map_add' y z := ?_, map_smul' a y := ?_ }, fun x ↦ key (hs _)⟩
  · rw [← map_add]
    exact key (by rw [map_add, hs, hs, hs])
  · obtain ⟨b, rfl⟩ := σ.surjective a
    rw [RingHomCompTriple.comp_apply, ← map_smulₛₗ]
    exact key (by rw [map_smulₛₗ, hs, hs])

/-- **Surjections with the same kernel have isomorphic targets.** Let `f : M → N` and `g : M → P` be
surjective, semilinear over `σ : R → S` and over `τ ∘ σ : R → T`, where `σ` is surjective and
`τ : S → T` is an isomorphism of rings. If `f` and `g` have the same kernel, then `g = e ∘ f` for an
isomorphism `e` which is semilinear over `τ`. If `f` and `g` are linear, use
`LinearMap.equivOfSurjectiveOfKerEq`. -/
theorem exists_linearEquiv_apply_eq_of_ker_eq {τ' : T →+* S} [RingHomInvPair τ τ']
    [RingHomInvPair τ' τ] {f : M →ₛₗ[σ] N} (hf : Function.Surjective f) {g : M →ₛₗ[υ] P}
    (hg : Function.Surjective g) (h : ker f = ker g) : ∃ e : N ≃ₛₗ[τ] P, ∀ x, e (f x) = g x := by
  have : RingHomSurjective τ := ⟨(RingHomInvPair.toRingEquiv τ τ').surjective⟩
  have : RingHomSurjective υ := RingHomSurjective.comp (σ₁₂ := σ) (σ₂₃ := τ)
  have : RingHomCompTriple υ τ' σ := ⟨by
    rw [← RingHomCompTriple.comp_eq (σ₁₂ := σ) (σ₂₃ := τ) (σ₁₃ := υ), ← RingHom.comp_assoc,
      RingHomInvPair.comp_eq, RingHom.id_comp]⟩
  obtain ⟨l, hl⟩ := exists_apply_apply_eq_of_ker_le (τ := τ) hf h.le
  obtain ⟨l', hl'⟩ := exists_apply_apply_eq_of_ker_le (τ := τ') hg h.ge
  exact ⟨.ofLinearMap l l' (ext <| hg.forall.mpr fun x ↦ by simp [hl, hl'])
    (ext <| hf.forall.mpr fun x ↦ by simp [hl, hl']), hl⟩

end LinearMap
