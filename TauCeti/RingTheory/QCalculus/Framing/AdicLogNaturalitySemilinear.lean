/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Transition
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Semilinear maps on principal décalage

Restriction of scalars commutes with décalage when the source
parameter maps to the target parameter. This supplies a map of
divided complexes without requiring a flat coefficient change.
-/

public noncomputable section

namespace CochainComplex

open CategoryTheory Limits

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (σ : R →+* S)
  {C : CochainComplex (ModuleCat.{w} R) ℤ} {D : CochainComplex (ModuleCat.{w} S) ℤ}
  {a : R} {b : S} (e : σ a = b) (hC : ∀ i, IsSMulRegular (C.X i) a)
  (hD : ∀ i, IsSMulRegular (D.X i) b)

local notation "res" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)

include e in
theorem restrictScalars_mul_param (M : ModuleCat.{w} S) :
    (ModuleCat.restrictScalars σ).map (b • 𝟙 M) =
      a • 𝟙 ((ModuleCat.restrictScalars σ).obj M) := by
  subst b
  rfl

variable (φ : C ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex _).obj D)

/-- Restrict a semilinear cochain map to the divisibility submodules. -/
def principalDecalageSemilinearMap (e : σ a = b) (φ : C ⟶ (res).obj D) :
    C.principalDecalage a hC ⟶ (res).obj (D.principalDecalage b hD) :=
  principalDecalageMap hC (fun i ↦ (hD i).moduleCat_obj
    (restrictScalars_mul_param σ e (D.X i))) φ ≫
  (mapPrincipalDecalageIso hD (ModuleCat.restrictScalars σ)
    (fun i ↦ restrictScalars_mul_param σ e (D.X i))).inv

theorem principalDecalageSemilinearMap_apply (i : ℤ) (x : C.decalageSubmodule a i) :
    Subtype.val (show D.decalageSubmodule b i from
      (principalDecalageSemilinearMap σ hC hD e φ).f i x) =
        (show D.X i from φ.f i x.val) := by
  let hr := fun i ↦ (hD i).moduleCat_obj (restrictScalars_mul_param σ e (D.X i))
  let y := (principalDecalageMap hC hr φ).f i x
  have h := map_subtype_mapPrincipalDecalageIso_inv_f_apply hD (ModuleCat.restrictScalars σ)
    (fun j ↦ restrictScalars_mul_param σ e (D.X j)) i y
  exact h.trans (principalDecalageMap_f_apply hC hr φ i x)

variable (hc : ∀ i : ℤ, i < 0 → IsZero (C.X i))
  (hd : ∀ i : ℤ, i < 0 → IsZero (D.X i))

@[reassoc]
theorem principalDecalageSemilinearMap_comparison :
    principalDecalageSemilinearMap σ hC hD e φ ≫
      (res).map (principalDecalageComparison hD hd) =
    principalDecalageComparison hC hc ≫ φ := by
  apply HomologicalComplex.hom_ext
  intro i
  refine ConcreteCategory.ext_apply fun x ↦ ?_
  change (principalDecalageComparison hD hd).f i
    (show D.decalageSubmodule b i from (principalDecalageSemilinearMap σ hC hD e φ).f i x) =
    (show D.X i from φ.f i ((principalDecalageComparison hC hc).f i x))
  rw [principalDecalageComparison_f_apply, principalDecalageSemilinearMap_apply,
    principalDecalageComparison_f_apply, map_smul]
  change _ = σ (a ^ i.toNat) • (show D.X i from φ.f i x.val)
  rw [map_pow, e]

end CochainComplex
