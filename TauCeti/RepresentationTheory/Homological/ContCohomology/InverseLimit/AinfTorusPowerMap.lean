/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusDilation

/-!
# Linearization of explicit power substitution on the continuous torus

The coefficientwise Frobenius pullback is followed by substitution on
the Laurent variables. The resulting weighted morphism factors through
a derived décalage isomorphism and becomes invertible away from the
cyclotomic product period.
-/

public noncomputable section

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory TauCeti TauCeti.Perfectoid DerivedCategory

universe w z v

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d r : ℕ) [IsDomain B]
  [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p (PreTilt B p)))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p (PreTilt B p)))]

local notation "A" => _root_.WittVector p (PreTilt B p)
local notation "Φ" => _root_.WittVector.frobeniusEquiv p (PreTilt B p)
local notation "F" => ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm (Φ ^ r)))
local notation "K" => Functor.obj (principalDecalage (toricMu_regular h)) (toricDerivedCochains h d)
local notation "η" => principalDecalage (toricXiTildeLevel_regular h r)

/-- Identify the linearized source with the integral complex at the new parameter. -/
def toricPowerSource : h.toricPullback d r ≅ Q.obj (h.toricLevelLogComplex d r) :=
  (F).mapDerivedCategory.mapIso (h.toricDerivedComparison d) ≪≫
    (F).mapDerivedCategoryFactors.app (h.toricLogComplex d) ≪≫
    Q.mapIso (h.toricLevelLogFrobenius d r).symm

/-- Linearized weighted substitution on the continuous torus. -/
def toricPowerMap : h.toricPullback d r ⟶ K :=
  (h.toricPowerSource d r).hom ≫ Q.map (h.toricLogPowerMap d r) ≫
    (h.toricDerivedComparison d).inv

/-- The isomorphism induced by divided substitution on the integral model. -/
def toricPowerIso : h.toricPullback d r ≅ (η).obj (K) := by
  have : IsIso (Q.map (h.toricDilation d r)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (h.quasiIso_toricDilation d r)
  exact h.toricPowerSource d r ≪≫ asIso (Q.map (h.toricDilation d r)) ≪≫
    (principalDecalageQIso (h.toricXiTildeLevel_regular r)
      (h.toricLogComplex_level_regular d r)).symm ≪≫
    (η).mapIso (h.toricDerivedComparison d).symm

theorem toricPowerMap_factorization :
    h.toricPowerMap d r = (h.toricPowerIso d r).hom ≫
      (η).map (h.toricDerivedComparison d).hom ≫
      principalDecalageComparisonQ (h.toricXiTildeLevel_regular r)
        (h.toricLogComplex_level_regular d r) (h.isZero_toricLogComplex_X d) ≫
      (h.toricDerivedComparison d).inv := by
  simp only [toricPowerMap, toricPowerIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Functor.mapIso_hom, principalDecalageComparisonQ_eq, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, toricLogPowerMap_eq,
    Iso.inv_hom_id_assoc]

variable [HasDerivedCategory.{v} (ModuleCat.{0} (Localization.Away (xiTildeLevel p ε r)))]

local notation "L" => ModuleCat.extendScalars
  (algebraMap A (Localization.Away (xiTildeLevel p ε r)))

theorem isIso_toricPowerMap_away :
    IsIso ((L).mapDerivedCategory.map (h.toricPowerMap d r)) := by
  have := isIso_extendScalars_principalDecalageComparisonQ (h.toricXiTildeLevel_regular r)
    (h.toricLogComplex_level_regular d r) (h.isZero_toricLogComplex_X d)
    (Localization.Away (xiTildeLevel p ε r)) (IsLocalization.Away.algebraMap_isUnit _)
  simp only [toricPowerMap_factorization, Functor.map_comp]
  infer_instance

end PreTilt.IsPrimitiveRootSystem
