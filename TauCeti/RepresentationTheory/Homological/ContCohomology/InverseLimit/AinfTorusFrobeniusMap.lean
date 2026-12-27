/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedConnective
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusFrobenius
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.Localization

/-!
# The Frobenius map on the continuous A_inf torus model

Transport the comparison from décalage through the integral logarithmic
complex. This gives a map from the Frobenius pullback which is invertible
over A_inf[1/φ(ξ)].
-/

public noncomputable section

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory Limits PadicInt TauCeti TauCeti.Perfectoid TauCeti.QTorus DerivedCategory

universe w z v

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d : ℕ)

local notation "A" => _root_.WittVector p (PreTilt B p)
local notation "Φ" => _root_.WittVector.frobeniusEquiv p (PreTilt B p)
local notation "F" => ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm Φ))

theorem isZero_toricLogComplex_X (i : ℤ) (hi : i < 0) : IsZero ((h.toricLogComplex d).X i) := by
  have := h.toricUnit_complete
  unfold toricLogComplex completedLogComplex
  erw [koszulCochainComplex_X, koszulCochainsInt_eq_bot hi, ModuleCat.isZero_iff_subsingleton]
  infer_instance

variable [IsDomain B]

theorem toricLogComplex_regular (n : ℤ) :
    IsSMulRegular ((h.toricLogComplex d).X n) (xiTilde p ε) := by
  have := h.toricUnit_complete
  unfold toricLogComplex completedLogComplex
  exact isSMulRegular_koszulCochainComplex_X _ _
    (AddMonoidAlgebra.isSMulRegular_completed _ h.toricXiTilde_regular.left) n

variable [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p (PreTilt B p)))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p (PreTilt B p)))]

local notation "K" => Functor.obj (principalDecalage (toricMu_regular h)) (toricDerivedCochains h d)
local notation "η" => principalDecalage (toricXiTilde_regular h)

/-- The comparison out of the second décalage, via nonnegative integral forms. -/
def toricDecalageMap : (η).obj (K) ⟶ K :=
  (η).map (h.toricDerivedComparison d).hom ≫
    principalDecalageComparisonQ h.toricXiTilde_regular (h.toricLogComplex_regular d)
      (h.isZero_toricLogComplex_X d) ≫
    (h.toricDerivedComparison d).inv

/-- Linearized Frobenius of the continuous toric complex. -/
def toricFrobeniusMap : (F).mapDerivedCategory.obj (K) ⟶ K :=
  (h.toricDerivedFrobenius d).hom ≫ h.toricDecalageMap d

variable [HasDerivedCategory.{v} (ModuleCat.{0} (Localization.Away (xiTilde p ε)))]

local notation "L" => ModuleCat.extendScalars (algebraMap A (Localization.Away (xiTilde p ε)))

theorem isIso_toricFrobeniusMap_away :
    IsIso ((L).mapDerivedCategory.map (h.toricFrobeniusMap d)) := by
  have := isIso_extendScalars_principalDecalageComparisonQ h.toricXiTilde_regular
    (h.toricLogComplex_regular d) (h.isZero_toricLogComplex_X d) (Localization.Away (xiTilde p ε))
      (IsLocalization.Away.algebraMap_isUnit _)
  simp only [toricFrobeniusMap, toricDecalageMap, Functor.map_comp]
  infer_instance

end PreTilt.IsPrimitiveRootSystem
