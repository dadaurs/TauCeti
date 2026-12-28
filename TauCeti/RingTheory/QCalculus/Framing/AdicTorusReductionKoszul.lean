/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Semilinear
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.Adjunction
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Reduction of a commuting Koszul complex modulo an ideal

For a finite family of directions, coefficientwise reduction is a base
change on each homogeneous summand. The transposed semilinear map is
therefore an isomorphism of cochain complexes, with no flatness hypothesis.
-/

public noncomputable section

open CategoryTheory TensorProduct

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] (J : Ideal R)

local notation "σ" => Ideal.Quotient.mk J
local notation "S" => R ⧸ J

private theorem exists_one_tmul_quotient (M : ModuleCat.{max u v} R)
    (z : (ModuleCat.extendScalars (σ)).obj M) :
    ∃ x : M, z = ((1 : S) ⊗ₜ[R] x) := by
  let e := TensorProduct.quotTensorEquivQuotSMul M J
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e z)
  refine ⟨x, e.injective ?_⟩
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  exact hx.symm

private theorem isIso_extend_quotient {M : ModuleCat.{max u v} R} {N : ModuleCat.{max u v} S}
    (f : M ⟶ (ModuleCat.restrictScalars (σ)).obj N)
    (hs : Function.Surjective f)
    (hk : ∀ x : M, f x = 0 → x ∈ J • (⊤ : Submodule R M)) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj (σ)).homEquiv M N).symm f) := by
  let e := (ModuleCat.extendRestrictScalarsAdj (σ)).homEquiv M N
  have h (x : M) : e.symm f ((1 : S) ⊗ₜ[R] x) = f x := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (e.apply_symm_apply f) x)
    exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (e.symm f) x).symm
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := exists_one_tmul_quotient J M a
    obtain ⟨y, rfl⟩ := exists_one_tmul_quotient J M b
    have he : f x = f y := (h x).symm.trans (hab.trans (h y))
    apply (TensorProduct.quotTensorEquivQuotSMul M J).injective
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.eq]
    exact hk _ (by rw [map_sub, he, sub_self])
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨_, h x⟩

variable {ι : Type v} {M N : Type (max u v)} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module (R ⧸ J) N] (g : M →ₛₗ[Ideal.Quotient.mk J] N)

theorem koszulCochainsInt_mem_smul_top [Finite ι] (k : ℤ) (x : koszulCochainsInt R ι M k)
    (hx : ∀ T, x.val T ∈ J • (⊤ : Submodule R M)) :
    x ∈ J • (⊤ : Submodule R (koszulCochainsInt R ι M k)) := by
  classical
  let := Fintype.ofFinite ι
  let F (T : Finset ι) : M →ₗ[R] koszulCochainsInt R ι M k :=
    if h : (T.card : ℤ) = k then
      (LinearMap.single R (fun _ : Finset ι ↦ M) T).codRestrict _
        (fun y ↦ mem_koszulCochainsInt.mpr fun U hu ↦ by
          have hne : U ≠ T := fun e ↦ hu (e.symm ▸ h)
          simp [Pi.single_eq_of_ne hne])
    else 0
  have he : ∑ T, F T (x.val T) = x := by
    apply Subtype.ext
    change Submodule.subtype _ (∑ T, F T (x.val T)) = x.val
    rw [map_sum]
    refine (Finset.sum_congr rfl fun T _ ↦ ?_).trans (Finset.univ_sum_single x.val)
    by_cases ht : (T.card : ℤ) = k
    · simp [F, ht]
    · simp [F, ht, mem_koszulCochainsInt.mp x.property T ht]
  exact he ▸ (Submodule.sum_mem (J • (⊤ : Submodule R (koszulCochainsInt R ι M k)))
    fun T _ ↦ Submodule.smul_top_le_comap_smul_top J (F T) (hx T))

variable [LinearOrder ι] {D : ι → Module.End R M} {E : ι → Module.End (R ⧸ J) N}
  (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (hE : Pairwise fun i j ↦ Commute (E i) (E j))
  (hg : ∀ i x, E i (g x) = g (D i x))

local notation "K" => koszulCochainComplex D hD
local notation "L" => koszulCochainComplex E hE
local notation "F" => Functor.mapHomologicalComplex (ModuleCat.extendScalars (σ))
  (ComplexShape.up ℤ)
local notation "adj" => Adjunction.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj (σ))
  (ComplexShape.up ℤ)

/-- Transpose the map of Koszul complexes along extension and restriction of scalars. -/
def koszulReductionMap : (F).obj (K) ⟶ L :=
  ((adj).homEquiv (K) (L)).symm (koszulSemilinearMap hD hE g hg)

theorem isIso_koszulReductionMap [Finite ι] (hs : Function.Surjective g)
    (hk : ∀ x, g x = 0 → x ∈ J • (⊤ : Submodule R M)) :
    IsIso (koszulReductionMap J g hD hE hg) := by
  suffices ∀ k, IsIso ((koszulReductionMap J g hD hE hg).f k) from
    HomologicalComplex.Hom.isIso_of_components _
  intro k
  rw [koszulReductionMap, Adjunction.mapHomologicalComplex_homEquiv_symm_f]
  refine isIso_extend_quotient J _ ?_ ?_
  · intro y
    change koszulCochainsInt (R ⧸ J) ι N k at y
    choose x hx using fun T ↦ hs (y.val T)
    let z : koszulCochainsInt R ι M k :=
      ⟨fun T ↦ if (T.card : ℤ) = k then x T else 0,
        mem_koszulCochainsInt.mpr fun T h ↦ ite_eq_right h⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    funext T
    erw [koszulSemilinearMap_f_apply_val]
    change g (if (T.card : ℤ) = k then x T else 0) = y.val T
    split
    · exact hx T
    · rename_i h
      rw [map_zero, mem_koszulCochainsInt.mp y.property T h]
  · intro x hx
    apply koszulCochainsInt_mem_smul_top J
    intro T
    apply hk
    rw [← koszulSemilinearMap_f_apply_val hD hE g hg k x T]
    exact congrFun (congrArg (fun z : koszulCochainsInt (R ⧸ J) ι N k ↦ z.val) hx) T

theorem koszulReductionMap_one_tmul (k : ℤ) (x : (K).X k) (T : Finset ι) :
    (((koszulReductionMap J g hD hE hg).f k) ((1 : S) ⊗ₜ[R] x)).val T = g (x.val T) := by
  have e := ((adj).homEquiv (K) (L)).apply_symm_apply (koszulSemilinearMap hD hE g hg)
  have h := congrArg (fun f ↦ f.f k) e
  rw [Adjunction.mapHomologicalComplex_homEquiv_f] at h
  have hx := ConcreteCategory.congr_hom h x
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at hx
  refine Eq.trans ?_ (koszulSemilinearMap_f_apply_val hD hE g hg k x T)
  exact congrFun (congrArg (fun z : koszulCochainsInt (R ⧸ J) ι N k ↦ z.val) hx) T

end TauCeti
