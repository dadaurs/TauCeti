/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogNaturalitySemilinear
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Divisibility transitions and semilinear maps

For nonnegative complexes the comparison to the underlying complex
detects the transition square. Semilinear quasi-isomorphisms also
remain quasi-isomorphisms after division at corresponding parameters.
-/

public noncomputable section

namespace CochainComplex

open CategoryTheory Limits

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (σ : R →+* S)
  {C : CochainComplex (ModuleCat.{w} R) ℤ} {D : CochainComplex (ModuleCat.{w} S) ℤ}
  {a c : R} {b d : S} (e : σ a = b) (hC : ∀ i, IsSMulRegular (C.X i) a)
  (hD : ∀ i, IsSMulRegular (D.X i) b)
  (φ : C ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex _).obj D)

local notation "res" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)

@[reassoc]
theorem principalDecalageSemilinearMap_transition
    (hc : ∀ i : ℤ, i < 0 → IsZero (C.X i)) (hd : ∀ i : ℤ, i < 0 → IsZero (D.X i))
    (e' : σ c = d) (hC' : ∀ i, IsSMulRegular (C.X i) c)
    (hD' : ∀ i, IsSMulRegular (D.X i) d) (hac : a ∣ c) :
    principalDecalageSemilinearMap σ hC' hD' e' φ ≫
      (res).map (principalDecalageTransition hD hD' hd
        (by rw [← e, ← e']; exact map_dvd σ hac)) =
    principalDecalageTransition hC hC' hc hac ≫
      principalDecalageSemilinearMap σ hC hD e φ := by
  rw [← cancel_mono ((res).map (principalDecalageComparison hD hd)), Category.assoc,
    Category.assoc, ← Functor.map_comp, principalDecalageTransition_comparison,
    principalDecalageSemilinearMap_comparison σ e' hC' hD' φ hc hd,
    principalDecalageSemilinearMap_comparison σ e hC hD φ hc hd,
    principalDecalageTransition_comparison_assoc]

@[reassoc]
theorem principalDecalageSemilinearMap_restrict :
    principalDecalageSemilinearMap σ hC hD e φ ≫
      (mapPrincipalDecalageIso hD (ModuleCat.restrictScalars σ)
        (fun i ↦ restrictScalars_mul_param σ e (D.X i))).hom =
      principalDecalageMap hC (fun i ↦ (hD i).moduleCat_obj
        (restrictScalars_mul_param σ e (D.X i))) φ := by
  apply HomologicalComplex.hom_ext
  intro i
  refine ConcreteCategory.ext_apply fun x ↦ ?_
  apply Subtype.ext
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, mapPrincipalDecalageIso_hom_f_apply,
    principalDecalageMap_f_apply]
  exact principalDecalageSemilinearMap_apply σ e hC hD φ i x

theorem quasiIso_principalDecalageSemilinearMap [QuasiIso φ] :
    QuasiIso (principalDecalageSemilinearMap σ hC hD e φ) := by
  rw [← quasiIso_iff_comp_right _
    (mapPrincipalDecalageIso hD (ModuleCat.restrictScalars σ)
      (fun i ↦ restrictScalars_mul_param σ e (D.X i))).hom,
    principalDecalageSemilinearMap_restrict]
  infer_instance

end CochainComplex
