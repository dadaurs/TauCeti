/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusPowerMap

/-!
# The semilinear Frobenius formula on integral toric forms

Compute the linearized chain map before passage to the derived category.
Only p^r-divisible weights occur in the image. Their coefficients are
Witt Frobenius iterates times the degree power of the product period.
-/

public noncomputable section

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory TauCeti TauCeti.Perfectoid TauCeti.QTorus AddMonoidAlgebra

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d r : ℕ) [IsDomain B]

local notation "A" => _root_.WittVector p (PreTilt B p)
local notation "Φ" => _root_.WittVector.frobeniusEquiv p (PreTilt B p)
local notation "F" => ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm (Φ ^ r)))
local notation "𝔞" => PadicInt.wittRootIdeal p h.toricUnit
local notation "L" => h.toricLogComplex d
local notation "E" => scaleExponent (p ^ r) (Fin d)

/-- Linearized map of integral logarithmic complexes. -/
def toricPowerChain : ((F).mapHomologicalComplex _).obj (L) ⟶ L :=
  (h.toricLevelLogFrobenius d r).inv ≫ h.toricLogPowerMap d r

/-- The underlying action on forms, viewed on the original coefficient module. -/
def toricPower (i : ℤ) (x : (L).X i) : (L).X i := (h.toricPowerChain d r).f i x

theorem toricPower_d (i j : ℤ) (x : (L).X i) :
    (L).d i j (h.toricPower d r i x) = h.toricPower d r j ((L).d i j x) :=
  ConcreteCategory.congr_hom ((h.toricPowerChain d r).comm i j) x

theorem toricPower_apply (i : ℤ) (x : (L).X i) (J : Finset (Fin d)) :
    (h.toricPower d r i x).val J =
      xiTildeLevel p ε r ^ i.toNat • adicDilation (𝔞) (p ^ r) (Fin d)
        (((h.toricLevelLogFrobenius d r).inv.f i x).val J) :=
  h.toricLogPowerMap_apply d r i _ J

variable [IsAdicComplete (PadicInt.wittRootIdeal p h.toricUnit)
  (_root_.WittVector p (PreTilt B p))]

theorem toricPower_coeff (i : ℤ) (x : (L).X i) (J : Finset (Fin d)) (m : Fin d → ℤ) :
    completedCoeff (𝔞) (E m) ((h.toricPower d r i x).val J) =
      xiTildeLevel p ε r ^ i.toNat * (Φ ^ r) (completedCoeff (𝔞) m (x.val J)) := by
  rw [toricPower_apply, map_smul, smul_eq_mul, adicDilation_apply,
    completedCoeff_mapDomain (𝔞) (E)
      (scaleExponent_injective _ _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)),
    toricLevelLogFrobenius_inv_coeff]

theorem toricPower_coeff_of_notMem (i : ℤ) (x : (L).X i) (J : Finset (Fin d)) (m : Fin d → ℤ)
    (hm : m ∉ Set.range E) :
    completedCoeff (𝔞) m ((h.toricPower d r i x).val J) = 0 := by
  rw [toricPower_apply, map_smul, smul_eq_mul, adicDilation_apply,
    completedCoeff_mapDomain_of_notMem (𝔞) (E) hm, mul_zero]

omit [IsAdicComplete (PadicInt.wittRootIdeal p h.toricUnit)
  (_root_.WittVector p (PreTilt B p))] in
theorem toricPower_smul (i : ℤ) (a : A) (x : (L).X i) :
    h.toricPower d r i (a • x) = (Φ ^ r) a • h.toricPower d r i x := by
  have := h.toricUnit_complete
  apply Subtype.ext
  funext J
  apply completedCoeff_ext (𝔞)
  intro m
  change _ = completedCoeff (𝔞) m ((Φ ^ r) a • (h.toricPower d r i x).val J)
  rw [map_smul, smul_eq_mul]
  by_cases hm : m ∈ Set.range E
  · obtain ⟨z, rfl⟩ := hm
    rw [toricPower_coeff, toricPower_coeff]
    change _ * (Φ ^ r) (completedCoeff (𝔞) z (a • x.val J)) = _
    rw [map_smul, smul_eq_mul, map_mul, mul_left_comm]
  · rw [toricPower_coeff_of_notMem _ _ _ _ _ _ _ hm,
      toricPower_coeff_of_notMem _ _ _ _ _ _ _ hm, mul_zero]

end PreTilt.IsPrimitiveRootSystem
