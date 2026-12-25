/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Semilinear isomorphisms between quotients

Let `φ : L → M` and `ψ : L → N` be surjective maps from a module `L` over `S` with the same kernel,
where `M` is a module over `R` and `N` is a module over `R'`, and the maps are semilinear over ring
homomorphisms `S → R` and `S → R'` which correspond under an isomorphism `σ : R ≃ R'`. Then `M` and
`N` are isomorphic by a `σ`-semilinear map which carries `φ x` to `ψ x`
(`LinearMap.exists_linearEquiv_of_ker_eq`). This compares two constructions of the same quotient
over two isomorphic rings, such as a perfect ring `A` of characteristic `p` and `W(A) ⧸ p`.
-/

public section

namespace LinearMap

variable {S R R' L M N : Type*} [Ring S] [Ring R] [Ring R'] [AddCommGroup L] [AddCommGroup M]
  [AddCommGroup N] [Module S L] [Module R M] [Module R' N] {ρ : S →+* R} {τ : S →+* R'}
  {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [RingHomCompTriple ρ σ τ]

/-- **Two quotients by the same kernel are isomorphic**: surjective semilinear maps `φ : L → M` and
`ψ : L → N` with the same kernel, over ring homomorphisms `S → R` and `S → R'` which correspond
under an isomorphism `R ≃ R'`, differ by a semilinear isomorphism `M ≃ N`. -/
theorem exists_linearEquiv_of_ker_eq [RingHomSurjective ρ] {φ : L →ₛₗ[ρ] M} {ψ : L →ₛₗ[τ] N}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (h : ker φ = ker ψ) :
    ∃ e : M ≃ₛₗ[σ] N, ∀ x, e (φ x) = ψ x := by
  have hiff (x y : L) : φ x = φ y ↔ ψ x = ψ y := by
    rw [← sub_eq_zero, ← map_sub, ← mem_ker, h, mem_ker, map_sub, sub_eq_zero]
  let s := Function.surjInv hφ
  have hs (m : M) : φ (s m) = m := Function.surjInv_eq hφ m
  let f : M →ₛₗ[σ] N :=
    { toFun m := ψ (s m)
      map_add' m m' := by rw [← map_add, ← hiff, map_add, hs, hs, hs]
      map_smul' r m := by
        obtain ⟨r, rfl⟩ := ρ.surjective r
        rw [← RingHom.comp_apply, RingHomCompTriple.comp_eq, ← map_smulₛₗ, ← hiff, map_smulₛₗ, hs,
          hs] }
  have hf (x : L) : f (φ x) = ψ x := (hiff _ _).mp (hs _)
  refine ⟨.ofBijective f ⟨fun m m' hm ↦ ?_, fun y ↦ ?_⟩, hf⟩
  · rw [← hs m, ← hs m', hiff]
    exact hm
  · obtain ⟨x, rfl⟩ := hψ y
    exact ⟨φ x, hf x⟩

end LinearMap
