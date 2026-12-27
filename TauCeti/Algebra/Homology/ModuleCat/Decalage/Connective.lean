/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The comparison from principal décalage to a nonnegative complex

Multiplication by f^n on the divided complex produces a natural cochain map.
In each degree multiplying the other way by f gives an inverse up to f^(n+1).
Consequently extending scalars to any ring in which f becomes a unit makes
the comparison an actual isomorphism of complexes.
-/

public noncomputable section

namespace CochainComplex

open CategoryTheory Limits

universe u v w

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ} {f : R}
  (hC : ∀ n, IsSMulRegular (C.X n) f) (hc : ∀ i : ℤ, i < 0 → IsZero (C.X i))

/-- The usual map from principal décalage of a nonnegative complex. -/
def principalDecalageComparison : C.principalDecalage f hC ⟶ C where
  f i := f ^ i.toNat • C.principalDecalageι f hC i
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    by_cases hi : i < 0
    · exact (isZero_principalDecalage_X hC (hc i hi)).eq_of_src _ _
    have e : (i + 1).toNat = i.toNat + 1 := by omega
    rw [Linear.comp_smul, Linear.smul_comp, ← smul_principalDecalage_d_comp_principalDecalageι,
      e, pow_succ, mul_smul]

theorem principalDecalageComparison_f (i : ℤ) :
    (principalDecalageComparison hC hc).f i = f ^ i.toNat • C.principalDecalageι f hC i := (rfl)

theorem principalDecalageComparison_f_apply (i : ℤ) (x : C.decalageSubmodule f i) :
    (principalDecalageComparison hC hc).f i x = f ^ i.toNat • x.val := by
  change f ^ i.toNat • (C.principalDecalageι f hC i x) = _
  rw [principalDecalageι_apply]

@[reassoc]
theorem principalDecalageComparison_naturality (hD : ∀ n, IsSMulRegular (D.X n) f)
    (hd : ∀ i : ℤ, i < 0 → IsZero (D.X i)) (φ : C ⟶ D) :
    principalDecalageMap hC hD φ ≫ principalDecalageComparison hD hd =
      principalDecalageComparison hC hc ≫ φ := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, principalDecalageComparison_f,
    principalDecalageComparison_f, Linear.comp_smul, Linear.smul_comp,
    principalDecalageMap_f_comp_principalDecalageι]

/-- Degreewise lift of scalar multiplication into the divisibility submodule. -/
def principalDecalageScalarLift (i : ℤ) : C.X i ⟶ (C.principalDecalage f hC).X i :=
  ModuleCat.ofHom ((f • LinearMap.id).codRestrict (C.decalageSubmodule f i)
    (C.smul_mem_decalageSubmodule f))

theorem comparison_scalarLift (i : ℤ) :
    (principalDecalageComparison hC hc).f i ≫ principalDecalageScalarLift hC i =
      f ^ (i.toNat + 1) • 𝟙 _ := by
  ext x
  change f • ((principalDecalageComparison hC hc).f i x) = f ^ (i.toNat + 1) • x.val
  rw [principalDecalageComparison_f_apply]
  rw [pow_succ', mul_smul]

theorem scalarLift_comparison (i : ℤ) :
    principalDecalageScalarLift hC i ≫ (principalDecalageComparison hC hc).f i =
      f ^ (i.toNat + 1) • 𝟙 _ := by
  ext x
  change (principalDecalageComparison hC hc).f i (principalDecalageScalarLift hC i x) =
    f ^ (i.toNat + 1) • x
  rw [principalDecalageComparison_f_apply]
  change f ^ i.toNat • (f • x) = f ^ (i.toNat + 1) • x
  rw [pow_succ, mul_smul]

variable {S : Type w} [CommRing S] (σ : R →+* S) (hσ : IsUnit (σ f))

include hσ in
theorem isIso_extendScalars_principalDecalageComparison :
    IsIso (((ModuleCat.extendScalars σ).mapHomologicalComplex _).map
      (principalDecalageComparison hC hc)) := by
  suffices ∀ i, IsIso ((((ModuleCat.extendScalars σ).mapHomologicalComplex _).map
      (principalDecalageComparison hC hc)).f i) from
    HomologicalComplex.Hom.isIso_of_components _
  intro i
  change IsIso ((ModuleCat.extendScalars σ).map ((principalDecalageComparison hC hc).f i))
  obtain ⟨a, ha⟩ := (hσ.pow (i.toNat + 1)).exists_right_inv
  refine ⟨a • (ModuleCat.extendScalars σ).map (principalDecalageScalarLift hC i), ?_, ?_⟩
  · rw [Linear.comp_smul, ← Functor.map_comp, comparison_scalarLift,
      ModuleCat.extendScalars_map_smul, map_pow, CategoryTheory.Functor.map_id,
      ← mul_smul, mul_comm, ha, one_smul]
  · rw [Linear.smul_comp, ← Functor.map_comp, scalarLift_comparison,
      ModuleCat.extendScalars_map_smul, map_pow, CategoryTheory.Functor.map_id,
      ← mul_smul, mul_comm, ha, one_smul]

end CochainComplex
