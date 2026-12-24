/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Grassmannian.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.Grassmannian.ValuationRing
import TauCeti.RingTheory.Spectrum.Prime.Rank.Idempotent

/-!
# Points of the Grassmannian over a product of rings

Let `R` be a commutative ring which is the product of a family of `R`-algebras `S i`, possibly
infinite, and let `M` be a finite `R`-module. This file shows that a point of the Grassmannian of
`M` over `R` is the same as a family of points of the Grassmannians of the `S i ⊗[R] M` over the
`S i`. The quotient by the glued point is the product of the given quotients. It is finite
projective over `R` because all of them are quotients of `(S i)ⁿ` for the same `n`, as `M` is
finite. For other modules `M` the map to the product of the quotients need not be surjective.

If the factors are valuation rings `V i` with fields of fractions `K i`, a family of points over
the `K i` extends uniquely to a point over `R`. This is the algebraic content of the valuative
criterion of properness for the Grassmannian, for products of valuation rings.

## Main results

* `Module.Grassmannian.existsUnique_forall_baseChange_eq`: points over the factors of a product of
  rings glue uniquely to a point over the product.
* `Module.Grassmannian.existsUnique_forall_baseChange_eq_of_valuationRing`: points over the fraction
  fields of the factors of a product of valuation rings extend uniquely to the product.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Lemma 6.2, for v-covers by products of valuation rings.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe w

open TensorProduct

namespace Module.Grassmannian

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
  {k : ℕ} {ι : Type*}

section Glue

variable {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
  (hS : Function.Bijective (RingHom.pi fun i ↦ algebraMap R (S i)))
include hS

omit [Module.Finite R M] in
/-- If `P` is the intersection of the inverse images of submodules `N i ⊆ S i ⊗[R] M`, the base
change of `P` to `S i` is `N i`. -/
private theorem baseChange_eq_of_mem_iff {N : ∀ i, Submodule (S i) (S i ⊗[R] M)} {P : Submodule R M}
    (hP : ∀ m, m ∈ P ↔ ∀ i, 1 ⊗ₜ m ∈ N i) (i : ι) : P.baseChange (S i) = N i := by
  classical
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact (hP m).1 hm i
  · -- Write `y = 1 ⊗ m`, and multiply `m` by the idempotent `r` of the `i`-th factor.
    obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective R M (S i)
      ((Function.surjective_eval i).comp hS.2) y
    obtain ⟨r, hr⟩ := hS.2 (Pi.single i 1)
    have hr' (j : ι) : algebraMap R (S j) r = Pi.single (M := S) i 1 j := congrFun hr j
    have h (j : ι) : (1 : S j) ⊗ₜ[R] (r • m) = Pi.single (M := S) i 1 j • (1 ⊗ₜ m) := by
      rw [tmul_smul, ← hr', algebraMap_smul]
    have hrm : r • m ∈ P := (hP _).2 fun j ↦ by
      rw [h]
      obtain rfl | hj := eq_or_ne j i
      · exact (N j).smul_mem _ hy
      · rw [Pi.single_eq_of_ne hj, zero_smul]
        exact (N j).zero_mem
    have := Submodule.tmul_mem_baseChange_of_mem (1 : S i) hrm
    rwa [h, Pi.single_eq_same, one_smul] at this

/-- For a finite module `M`, surjections from `M` to projective `S i`-modules `T i` give a
surjection to their product, which is a projective module over `R = ∏ i, S i`. -/
private theorem surjective_pi_and_projective_pi {T : ι → Type*} [∀ i, AddCommGroup (T i)]
    [∀ i, Module R (T i)] [∀ i, Module (S i) (T i)] [∀ i, IsScalarTower R (S i) (T i)]
    [∀ i, Module.Projective (S i) (T i)] {f : ∀ i, M →ₗ[R] T i}
    (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (LinearMap.pi f) ∧ Module.Projective R (∀ i, T i) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  let w (i : ι) (l : Fin n) : T i := f i (π (Pi.single l 1))
  let h (i : ι) : (Fin n → S i) →ₗ[S i] T i := Fintype.linearCombination (S i) (w i)
  have hw (i : ι) (r : Fin n → R) : f i (π r) = h i fun l ↦ algebraMap R (S i) (r l) := by
    conv_lhs => rw [pi_eq_sum_univ' r]
    simp [h, w, Fintype.linearCombination_apply, algebraMap_smul]
  -- Sections of the maps `(S i)ⁿ → T i` give a section of `Rⁿ → ∏ i, T i`.
  choose g hg using fun i ↦ Module.projective_lifting_property (h i) LinearMap.id fun y ↦ by
    obtain ⟨m, rfl⟩ := hf i y
    obtain ⟨r, rfl⟩ := hπ m
    exact ⟨_, (hw i r).symm⟩
  let e : R ≃ₗ[R] ∀ i, S i :=
    LinearEquiv.ofBijective (LinearMap.pi fun i ↦ Algebra.linearMap R (S i)) hS
  let σ : (∀ i, T i) →ₗ[R] (Fin n → R) := LinearMap.pi fun l ↦ e.symm.toLinearMap ∘ₗ
    LinearMap.pi fun i ↦ (LinearMap.proj l ∘ₗ g i).restrictScalars R ∘ₗ LinearMap.proj i
  have hσ : (LinearMap.pi f ∘ₗ π) ∘ₗ σ = LinearMap.id := LinearMap.ext fun y ↦ funext fun i ↦ by
    have hl (l : Fin n) : algebraMap R (S i) (σ y l) = g i (y i) l :=
      congrFun (e.apply_symm_apply fun i ↦ g i (y i) l) i
    simpa [hw, hl] using LinearMap.congr_fun (hg i) (y i)
  exact ⟨.of_comp (LinearMap.surjective_of_comp_eq_id _ (LinearMap.pi f ∘ₗ π) hσ), .of_split σ _ hσ⟩

end Glue

/-- **Points of the Grassmannian over a product of rings.** Let `R` be the product of a family of
`R`-algebras `S i`, and let `M` be a finite `R`-module. For every family of points
`N i ∈ G(k, S i ⊗[R] M; S i)` there is a unique point of `G(k, M; R)` with base changes `N i`. -/
theorem existsUnique_forall_baseChange_eq {S : ι → Type w} [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] (hS : Function.Bijective (RingHom.pi fun i ↦ algebraMap R (S i)))
    (N : ∀ i, G(k, S i ⊗[R] M; S i)) :
    ∃! N₀ : G(k, M; R), ∀ i, N₀.baseChange (S i) = N i := by
  let f (i : ι) : M →ₗ[R] (S i ⊗[R] M) ⧸ (N i).toSubmodule :=
    (N i).toSubmodule.mkQ.restrictScalars R ∘ₗ TensorProduct.mk R (S i) M 1
  have hmem (m : M) : m ∈ (LinearMap.pi f).ker ↔ ∀ i, 1 ⊗ₜ m ∈ (N i).toSubmodule := by
    simp [f, funext_iff]
  have hker := baseChange_eq_of_mem_iff hS hmem
  obtain ⟨hf, _⟩ := surjective_pi_and_projective_pi hS (f := f) fun i ↦
    (Submodule.mkQ_surjective _).comp <| TensorProduct.mk_surjective _ _ _ <|
      (Function.surjective_eval i).comp hS.2
  have := Module.Finite.of_surjective _ hf
  -- The product of the quotients has rank `k`, since its base change to `S i` is the `i`-th one.
  have hrank := (TauCeti.rankIdempotent_eq_one_iff (R := R) (n := k)
    (P := ∀ i, (S i ⊗[R] M) ⧸ (N i).toSubmodule)).1 <| hS.1 <| funext fun i ↦ by
      let e := (Submodule.quotEquivOfEq _ _ ((hker i).symm.trans
        (LinearMap.ker_baseChange_of_surjective (S i) _ hf).symm)).trans
          (((LinearMap.pi f).baseChange (S i)).quotKerEquivOfSurjective
            (LinearMap.baseChange_surjective _ hf))
      rw [RingHom.pi_apply, RingHom.pi_apply, TauCeti.algebraMap_rankIdempotent, map_one,
        TauCeti.rankIdempotent_eq_one_iff, ← rankAtStalk_eq_of_equiv e]
      exact (N i).rankAtStalk_eq
  refine ⟨ofSurjective _ hf hrank, fun i ↦ Grassmannian.ext ?_, fun N₁ hN₁ ↦ eq_of_le fun m hm ↦ ?_⟩
  · rw [toSubmodule_baseChange, toSubmodule_ofSurjective, hker]
  · rw [toSubmodule_ofSurjective, hmem]
    intro i
    rw [← hN₁ i, toSubmodule_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hm

/-- **Points over the fraction fields of a product of valuation rings extend.** Let `R` be the
product of a family of valuation rings `V i` with fields of fractions `K i`, and let `M` be a finite
`R`-module. For every family of points `N i ∈ G(k, K i ⊗[R] M; K i)` there is a unique point of
`G(k, M; R)` with base changes `N i`. -/
theorem existsUnique_forall_baseChange_eq_of_valuationRing {V K : ι → Type w} [∀ i, CommRing (V i)]
    [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CommRing (K i)] [∀ i, Algebra R (V i)]
    [∀ i, Algebra R (K i)] [∀ i, Algebra (V i) (K i)] [∀ i, IsScalarTower R (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)]
    (hV : Function.Bijective (RingHom.pi fun i ↦ algebraMap R (V i)))
    (N : ∀ i, G(k, K i ⊗[R] M; K i)) :
    ∃! N₀ : G(k, M; R), ∀ i, N₀.baseChange (K i) = N i := by
  choose N' hN' using fun i ↦
    letI := IsFractionRing.toField (V i) (K := K i)
    exists_map_eq_of_valuationRing (V := V i) (N i)
  obtain ⟨N₀, hN₀, huniq⟩ := existsUnique_forall_baseChange_eq hV N'
  refine ⟨N₀, fun i ↦ ?_, fun N₁ hN₁ ↦ huniq N₁ fun i ↦ ?_⟩
  · rw [← map_baseChange (IsScalarTower.toAlgHom R (V i) (K i)), hN₀, hN']
  · refine map_injective (f := IsScalarTower.toAlgHom R (V i) (K i))
      (IsFractionRing.injective (V i) (K i)) ?_
    rw [map_baseChange, hN₁, hN']

end Module.Grassmannian
