/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Transition
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusIterate

/-!
# Transition maps for the Frobenius pullbacks of the continuous torus complex

Transport the divisibility transitions between cyclotomic décalages through
the logarithmic comparison. These maps are transitive, preserve the maps to
the original complex and become invertible after inverting the larger product.
-/

public noncomputable section

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory TauCeti TauCeti.Perfectoid TauCeti.QTorus DerivedCategory

universe w z v

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d r : ℕ) [IsDomain B]

local notation "A" => _root_.WittVector p (PreTilt B p)
local notation "Φ" => _root_.WittVector.frobeniusEquiv p (PreTilt B p)
local notation "F" => ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm (Φ ^ r)))

theorem toricLogComplex_level_regular (n : ℤ) :
    IsSMulRegular ((h.toricLogComplex d).X n) (xiTildeLevel p ε r) := by
  have := h.toricUnit_complete
  unfold toricLogComplex completedLogComplex
  exact isSMulRegular_koszulCochainComplex_X _ _
    (AddMonoidAlgebra.isSMulRegular_completed _ (h.toricXiTildeLevel_regular r).left) n

omit [IsAdicComplete (Ideal.span {(p : B)}) B] [IsDomain B] in
theorem toricLevel_dvd (ε : PreTilt B p) {r s : ℕ} (hrs : r ≤ s) :
    xiTildeLevel p ε r ∣ xiTildeLevel p ε s := by
  induction hrs with
  | refl => exact dvd_refl _
  | step _ ih => rw [xiTildeLevel_succ]; exact ih.trans (dvd_mul_right _ _)

variable [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p (PreTilt B p)))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p (PreTilt B p)))]

local notation "K" => Functor.obj (principalDecalage (toricMu_regular h)) (toricDerivedCochains h d)
local notation "η" => principalDecalage (toricXiTildeLevel_regular h r)

/-- The r-th pullback of the continuous toric calculation. -/
abbrev toricPullback := (F).mapDerivedCategory.obj (K)

/-- Comparison with a nonnegative representative of the product décalage. -/
def toricLevelComparison :
    h.toricPullback d r ≅ Q.obj ((h.toricLogComplex d).principalDecalage (xiTildeLevel p ε r)
      (h.toricLogComplex_level_regular d r)) :=
  h.toricDerivedFrobeniusLevel d r ≪≫ (η).mapIso (h.toricDerivedComparison d) ≪≫
    principalDecalageQIso (h.toricXiTildeLevel_regular r) (h.toricLogComplex_level_regular d r)

/-- Comparison to the original object at any Frobenius level. -/
def toricFrobeniusLevelMap : h.toricPullback d r ⟶ K :=
  (h.toricLevelComparison d r).hom ≫ Q.map (CochainComplex.principalDecalageComparison
    (h.toricLogComplex_level_regular d r) (h.isZero_toricLogComplex_X d)) ≫
    (h.toricDerivedComparison d).inv

theorem toricFrobeniusLevelMap_eq :
    h.toricFrobeniusLevelMap d r =
      (h.toricDerivedFrobeniusLevel d r).hom ≫ (η).map (h.toricDerivedComparison d).hom ≫
        principalDecalageComparisonQ (h.toricXiTildeLevel_regular r)
          (h.toricLogComplex_level_regular d r) (h.isZero_toricLogComplex_X d) ≫
          (h.toricDerivedComparison d).inv := by
  simp only [toricFrobeniusLevelMap, toricLevelComparison, Iso.trans_hom,
    Functor.mapIso_hom, principalDecalageComparisonQ_eq, Category.assoc]

variable {r s t : ℕ}

/-- Transition from a higher Frobenius pullback to a lower one. -/
def toricLevelTransition (hrs : r ≤ s) : h.toricPullback d s ⟶ h.toricPullback d r :=
  (h.toricLevelComparison d s).hom ≫
    Q.map (CochainComplex.principalDecalageTransition (h.toricLogComplex_level_regular d r)
      (h.toricLogComplex_level_regular d s) (h.isZero_toricLogComplex_X d)
      (toricLevel_dvd ε hrs)) ≫ (h.toricLevelComparison d r).inv

@[simp]
theorem toricLevelTransition_refl (r : ℕ) :
    h.toricLevelTransition d (le_refl r) = 𝟙 _ := by
  simp [toricLevelTransition]

@[reassoc]
theorem toricLevelTransition_trans (hrs : r ≤ s) (hst : s ≤ t) :
    h.toricLevelTransition d hst ≫ h.toricLevelTransition d hrs =
      h.toricLevelTransition d (hrs.trans hst) := by
  simp only [toricLevelTransition, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, CochainComplex.principalDecalageTransition_trans]

@[reassoc]
theorem toricLevelTransition_map (hrs : r ≤ s) :
    h.toricLevelTransition d hrs ≫ h.toricFrobeniusLevelMap d r =
      h.toricFrobeniusLevelMap d s := by
  simp only [toricLevelTransition, toricFrobeniusLevelMap, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, CochainComplex.principalDecalageTransition_comparison]

variable [HasDerivedCategory.{v} (ModuleCat.{0} (Localization.Away (xiTildeLevel p ε s)))]

local notation "L" => ModuleCat.extendScalars
  (algebraMap A (Localization.Away (xiTildeLevel p ε s)))

theorem isIso_toricFrobeniusLevelMap_away (hrs : r ≤ s) :
    IsIso ((L).mapDerivedCategory.map (h.toricFrobeniusLevelMap d r)) := by
  have hu : IsUnit (algebraMap A (Localization.Away (xiTildeLevel p ε s)) (xiTildeLevel p ε r)) :=
    isUnit_of_dvd_unit (map_dvd _ (toricLevel_dvd ε hrs))
      (IsLocalization.Away.algebraMap_isUnit _)
  have := isIso_extendScalars_principalDecalageComparisonQ (h.toricXiTildeLevel_regular r)
    (h.toricLogComplex_level_regular d r) (h.isZero_toricLogComplex_X d) _ hu
  simp only [toricFrobeniusLevelMap_eq, Functor.map_comp]
  infer_instance

theorem isIso_toricLevelTransition_away (hrs : r ≤ s) :
    IsIso ((L).mapDerivedCategory.map (h.toricLevelTransition d hrs)) := by
  have := h.isIso_toricFrobeniusLevelMap_away d hrs
  rw [← isIso_comp_right_iff _ ((L).mapDerivedCategory.map (h.toricFrobeniusLevelMap d r)),
    ← Functor.map_comp, toricLevelTransition_map]
  exact h.isIso_toricFrobeniusLevelMap_away d (le_refl s)

end PreTilt.IsPrimitiveRootSystem
