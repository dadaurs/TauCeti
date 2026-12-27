/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear equations for matrices of intertwining maps

If two semilinear automorphisms have transition coefficients over a smaller
ring, the matrix entries of an intertwiner satisfy a linear difference system
over that ring. Only the forward transition for the source and the inverse
transition for the target are needed.
-/

public section

open Module

namespace Module.Basis

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {L W M N ι κ : Type*} [CommRing L] [CommRing W] [AddCommGroup M] [Module W M]
  [AddCommGroup N] [Module W N] [Fintype ι] [Fintype κ] {σ : W ≃+* W}
  (b : Basis ι W M) (d : Basis κ W N) (F : M ≃ₛₗ[(σ : W →+* W)] M)
  (G : N ≃ₛₗ[(σ : W →+* W)] N)

/-- The matrix entries of an intertwiner transform by the two basis changes. -/
theorem map_repr_of_intertwines (u : M →ₗ[W] N) (hu : ∀ x, G (u x) = u (F x)) (i : ι) (j : κ) :
    σ (d.repr (u (b i)) j) = ∑ l : ι × κ,
      (b.repr (F (b i)) l.1 * (d.mapₛₗ G).repr (d l.2) j) * d.repr (u (b l.1)) l.2 := by
  have he : σ (d.repr (u (b i)) j) = (d.mapₛₗ G).repr (u (F (b i))) j := by
    rw [Basis.mapₛₗ_repr, G.symm_apply_eq.mpr (hu _).symm]
    rfl
  rw [he, Fintype.sum_prod_type]
  conv_lhs => rw [← b.sum_repr (F (b i))]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [← d.sum_repr (u (b k))]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, mul_comm (d.repr _ _)]

/-- The coefficient matrix of the system descends independently of the intertwiner. -/
theorem exists_system_of_intertwines (r : L →+* W)
    (hF : ∀ i k, b.repr (F (b i)) k ∈ Set.range r)
    (hG : ∀ j l, (d.mapₛₗ G).repr (d j) l ∈ Set.range r) :
    ∃ A : ι × κ → ι × κ → L, ∀ u : M →ₗ[W] N, (∀ x, G (u x) = u (F x)) →
      ∀ i : ι × κ, σ (d.repr (u (b i.1)) i.2) =
        ∑ j : ι × κ, r (A i j) * d.repr (u (b j.1)) j.2 := by
  choose a ha using hF
  choose c hc using hG
  refine ⟨fun i j ↦ a i.1 j.1 * c j.2 i.2, fun u hu i ↦ ?_⟩
  simp only [map_mul, ha, hc]
  exact b.map_repr_of_intertwines d F G u hu i.1 i.2

end Module.Basis
