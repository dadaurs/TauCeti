/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.Demazure.Incidence
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Semilinear

/-!
# The first steps of Demazure filtrations as subspaces of the reduction

Let `R` be a discrete valuation ring with maximal ideal `𝔪 = (ϖ)`, let `N` be an `R`-module and
`L` a submodule of `N`, such that `N ⧸ L` has length `∑ j, μ j`. The first step of a Demazure
filtration of type `μ` on `N ⧸ L` is `P ⧸ L` for a submodule `P` of `N` that contains `𝔪 N` and `L`,
with `N ⧸ P` of length `#{j | 0 < μ j}`. Such submodules `P` correspond to subspaces `F` of the
residue field vector space `V = N ⧸ 𝔪 N`. This file states the criterion of
`Ideal.DemazureFiltration.nonempty_sub_one_iff_of_length_eq` for `P ⧸ L` to carry a Demazure
filtration of type `μ - 1` in terms of `F`. The condition is that `F` meets each subspace

`C k = {x | ϖ ^ k x ∈ 𝔪 ^ (k + 1) N + L} ⧸ 𝔪 N`

of `V` in dimension at least `∑ j, min k (μ j - 1) + dim V - ℓ((N ⧸ L) ⧸ 𝔪 ^ (k + 1))`. For `k = 0`
it says that `F` contains `C 0`, the image of `L`. The space `V` is given with a semilinear map
`N → V` whose kernel is `𝔪 N`, along a surjection from `R` to a field, instead of as a quotient.

In the application `N` and `L` are lattices over the Witt vectors of a perfect field. Then `V` does
not depend on `L`, and its subspaces correspond to the elementary modifications of `N`.

## Main results

* `Ideal.DemazureFiltration.le_comap_and_nonempty_sub_one_iff`: the criterion in terms of `F`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.14.
-/

public section

open Finset IsLocalRing Module

namespace Submodule

/-- The preimage of `I (N ⧸ L)` in `N` is `I N + L`. -/
private theorem comap_mkQ_smul_top {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (I : Ideal R) (L : Submodule R N) :
    (I • (⊤ : Submodule R (N ⧸ L))).comap L.mkQ = I • ⊤ ⊔ L := by
  rw [comap_smul_top_of_surjective I _ L.mkQ_surjective, ker_mkQ]

/-- For submodules `X ≤ Y` that contain `ker q`, the images of `X` and `Y` under `q` differ in
dimension by the length of `Y ⧸ X`. -/
private theorem finrank_map_eq_add {R : Type*} [Ring R] {κ : Type*} [Field κ] {σ : R →+* κ}
    [RingHomSurjective σ] {N : Type*} [AddCommGroup N] [Module R N] {V : Type*} [AddCommGroup V]
    [Module κ V] [FiniteDimensional κ V] {q : N →ₛₗ[σ] V} {X Y : Submodule R N}
    (hX : LinearMap.ker q ≤ X) (hXY : X ≤ Y) :
    (finrank κ ↥(Y.map q) : ℕ∞) =
      Module.length R (↥Y ⧸ X.comap Y.subtype) + finrank κ ↥(X.map q) := by
  rw [← Module.length_eq_finrank, ← Module.length_eq_finrank, ← q.length_quotient_comap_ker,
    ← q.length_quotient_comap_ker, TauCeti.length_quotient_comap_subtype_eq_add hX hXY, add_comm]

end Submodule

namespace Ideal.DemazureFiltration

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {κ : Type*} [Field κ]
  {σ : R →+* κ} [RingHomSurjective σ] {N : Type*} [AddCommGroup N] [Module R N] {V : Type*}
  [AddCommGroup V] [Module κ V]

/-- For `F ⊇ C 0`, the dimension of `F ∩ C k` is that of `C 0`, plus the length of the intersection
of `P ⧸ (𝔪 N + L)`, for the preimage `P` of `F` in `N`, with the kernel of `ϖ ^ k` on
`M ⧸ 𝔪 M → M ⧸ 𝔪 ^ (k + 1) M`, where `M = N ⧸ L`. -/
private theorem finrank_inf_map_eq_add [FiniteDimensional κ V] {ϖ : R} (hϖ : Irreducible ϖ)
    {q : N →ₛₗ[σ] V} (hker : LinearMap.ker q = maximalIdeal R • ⊤)
    {L : Submodule R N} {F : Submodule κ V} (hLF : L ≤ F.comap q) (k : ℕ) :
    (finrank κ ↥(F ⊓ ((maximalIdeal R ^ (k + 1) • ⊤ ⊔ L).comap
      (ϖ ^ k • LinearMap.id)).map q) : ℕ∞) =
      Module.length R (↥((F.comap q).map L.mkQ ⊓ (maximalIdeal R ^ (k + 1) •
        (⊤ : Submodule R (N ⧸ L))).comap (ϖ ^ k • LinearMap.id)) ⧸
          (maximalIdeal R • (⊤ : Submodule R (N ⧸ L))).comap (Submodule.subtype _)) +
        finrank κ ↥((maximalIdeal R • ⊤ ⊔ L).map q) := by
  let D := (maximalIdeal R ^ (k + 1) • ⊤ ⊔ L).comap (ϖ ^ k • LinearMap.id : N →ₗ[R] N)
  have hle : maximalIdeal R • ⊤ ⊔ L ≤ F.comap q ⊓ D := by
    refine sup_le (le_inf (hker ▸ Submodule.comap_mono bot_le) ?_) (le_inf hLF fun x hx ↦
      Submodule.mem_sup_right (L.smul_mem _ hx))
    refine Submodule.smul_le.mpr fun r hr x _ ↦ Submodule.mem_sup_left ?_
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, pow_succ]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_mul
      (Ideal.pow_mem_pow ((mem_maximalIdeal ϖ).mpr hϖ.not_isUnit) k) hr) trivial
  have hmap : (F.comap q ⊓ D).map q = F ⊓ D.map q := by
    rw [inf_comm, inf_comm F]
    exact SetLike.coe_injective (Set.image_inter_preimage q _ _)
  have hcomap : ((F.comap q).map L.mkQ ⊓ (maximalIdeal R ^ (k + 1) •
        (⊤ : Submodule R (N ⧸ L))).comap (ϖ ^ k • LinearMap.id)).comap L.mkQ = F.comap q ⊓ D := by
    rw [Submodule.comap_inf, Submodule.comap_map_mkQ, sup_eq_right.mpr hLF]
    exact congrArg (F.comap q ⊓ ·) <| congrArg (Submodule.comap (ϖ ^ k • LinearMap.id))
      (Submodule.comap_mkQ_smul_top _ L)
  rw [← LinearMap.length_comap_quotient_comap L.mkQ_surjective, Submodule.comap_mkQ_smul_top,
    ← hmap, Submodule.finrank_map_eq_add (hker ▸ le_sup_left) hle, hcomap]

variable {J : Type*} [Fintype J] {μ : J → ℕ}

/-- **The first step as a subspace of the reduction.** Let `R` be a discrete valuation ring with
maximal ideal `𝔪 = (ϖ)` and `N` an `R`-module. Let `q : N → V` be surjective with kernel `𝔪 N`, onto
a finite-dimensional vector space over a field `κ`, semilinear along a surjection `R → κ`. Let `L`
be a submodule of `N` with `N ⧸ L` of length `∑ j, μ j`, let `F` be a subspace of `V` of codimension
`#{j | 0 < μ j}`, and `P` its preimage in `N`. Then `P` contains `L` and `P ⧸ L` carries a Demazure
filtration of type `μ - 1`, if and only if for every `k` the intersection of `F` with the image of
`{x | ϖ ^ k x ∈ 𝔪 ^ (k + 1) N + L}` has dimension at least
`∑ j, min k (μ j - 1) + dim V - ℓ((N ⧸ L) ⧸ 𝔪 ^ (k + 1))`. -/
theorem le_comap_and_nonempty_sub_one_iff [FiniteDimensional κ V] {ϖ : R} (hϖ : Irreducible ϖ)
    {q : N →ₛₗ[σ] V} (hq : Function.Surjective q) (hker : LinearMap.ker q = maximalIdeal R • ⊤)
    {L : Submodule R N} {F : Submodule κ V}
    (hL : Module.length R (N ⧸ L) = (∑ j, μ j : ℕ)) (hF : finrank κ (V ⧸ F) = #{j | 0 < μ j}) :
    L ≤ F.comap q ∧
        Nonempty ((maximalIdeal R).DemazureFiltration (μ - 1) ((F.comap q).map L.mkQ)) ↔ ∀ k,
      ((∑ j, min k (μ j - 1) + finrank κ V : ℕ) : ℕ∞) ≤
        Module.length R ((N ⧸ L) ⧸ maximalIdeal R ^ (k + 1) • (⊤ : Submodule R (N ⧸ L))) +
          finrank κ ↥(F ⊓ ((maximalIdeal R ^ (k + 1) • ⊤ ⊔ L).comap
            (ϖ ^ k • LinearMap.id)).map q) := by
  have hC : LinearMap.ker q ≤ maximalIdeal R • ⊤ ⊔ L := hker ▸ le_sup_left
  have hquot {X : Submodule R N} (hX : LinearMap.ker q ≤ X) :
      (finrank κ V : ℕ∞) = Module.length R (N ⧸ X) + finrank κ ↥(X.map q) := by
    have h := Submodule.finrank_map_eq_add hX le_top
    rwa [Submodule.map_top, LinearMap.range_eq_top.mpr hq, finrank_top,
      TauCeti.length_quotient_comap_subtype_top] at h
  have hM (k : ℕ) : Module.length R ((N ⧸ L) ⧸ maximalIdeal R ^ k • (⊤ : Submodule R (N ⧸ L))) =
      Module.length R (N ⧸ maximalIdeal R ^ k • ⊤ ⊔ L) := by
    rw [← Submodule.comap_mkQ_smul_top, L.mkQ.length_quotient_comap_of_surjective L.mkQ_surjective]
  have hM₁ := hM 1
  rw [pow_one] at hM₁
  by_cases hLF : L ≤ F.comap q
  · rw [and_iff_right hLF, nonempty_sub_one_iff_of_length_eq hϖ ?_ hL ?_]
    · refine forall_congr' fun k ↦ ?_
      rw [finrank_inf_map_eq_add hϖ hker hLF, ← add_assoc, Nat.cast_add, hquot hC, ← add_assoc,
        hM₁]
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).symm
    · rw [← L.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'', ← hker]
      exact Submodule.map_mono (Submodule.comap_mono bot_le)
    · have h := hquot (X := F.comap q) (Submodule.comap_mono bot_le)
      rw [Submodule.map_comap_eq_of_surjective hq, ← F.finrank_quotient_add_finrank, hF,
        Nat.cast_add] at h
      rw [← L.mkQ.length_quotient_comap_of_surjective L.mkQ_surjective, Submodule.comap_map_mkQ,
        sup_eq_right.mpr hLF]
      exact (WithTop.add_right_cancel (ENat.natCast_ne_top _) h).symm
  · refine iff_of_false (fun h ↦ hLF h.1) fun h ↦ hLF ?_
    have hD : (maximalIdeal R ^ (0 + 1) • ⊤ ⊔ L).comap (ϖ ^ 0 • LinearMap.id) =
        maximalIdeal R • ⊤ ⊔ L := by simp
    have h₀ := h 0
    rw [hD, hM, zero_add, pow_one, Nat.cast_add, hquot hC, sum_eq_zero fun _ _ ↦ Nat.zero_min _,
      Nat.cast_zero, zero_add] at h₀
    have h₁ := Nat.cast_le.mp ((ENat.add_le_add_iff_left (ne_top_of_le_ne_top
      (ENat.natCast_ne_top (finrank κ V)) (hquot hC ▸ le_self_add))).mp h₀)
    exact le_sup_right.trans (Submodule.map_le_iff_le_comap.mp (inf_eq_right.mp
      (Submodule.eq_of_le_of_finrank_le inf_le_right h₁)))

end Ideal.DemazureFiltration
