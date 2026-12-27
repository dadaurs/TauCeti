/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusShift
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusCoefficients
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Frobenius pullback on the continuous toric model

For the Witt Frobenius automorphism φ, scalar pullback is restriction
along φ⁻¹. On the logarithmic complex this replaces q by q^p. The
substitution on the full root tower then identifies Frobenius pullback
with derived décalage by φ(ξ) on the continuous toric model.
-/

public noncomputable section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  (ε : S)

local notation "A" => _root_.WittVector p S
local notation "𝔞" => Ideal.span {(p : A), mu p ε}
local notation "Φ" => _root_.WittVector.frobeniusEquiv p S

theorem frobenius_span_natCast_mu :
    (𝔞) ≤ (𝔞).radical.comap (Φ).toRingHom := by
  apply Ideal.span_le.mpr
  rintro x (rfl | hx)
  · change (Φ) (p : A) ∈ (𝔞).radical
    rw [map_natCast]
    exact Ideal.le_radical (Ideal.subset_span (by simp))
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    change (Φ) (mu p ε) ∈ (𝔞).radical
    rw [frobeniusEquiv_mu_eq_xiTilde_mul]
    exact Ideal.le_radical (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem inverse_frobenius_span_natCast_mu :
    (𝔞) ≤ (𝔞).radical.comap (Φ).symm.toRingHom := by
  apply Ideal.span_le.mpr
  rintro x (rfl | hx)
  · change (Φ).symm (p : A) ∈ (𝔞).radical
    rw [map_natCast]
    exact Ideal.le_radical (Ideal.subset_span (by simp))
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    change (Φ).symm (mu p ε) ∈ (𝔞).radical
    refine ⟨p, ?_⟩
    have hd : (p : A) ∣ mu p ε - (Φ).symm (mu p ε) ^ p := by
      have hd := (_root_.WittVector.isFrobeniusLift_frobenius p S).dvd_sub_pow
        ((Φ).symm (mu p ε))
      change (p : A) ∣ (Φ) ((Φ).symm (mu p ε)) - _ at hd
      rwa [RingEquiv.apply_symm_apply] at hd
    have hh := (𝔞).mem_of_dvd hd (Ideal.subset_span (by simp))
    simpa only [sub_sub_cancel] using (𝔞).sub_mem
      (show mu p ε ∈ (𝔞) from Ideal.subset_span (by simp)) hh

end TauCeti.Perfectoid

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory PadicInt TauCeti TauCeti.Perfectoid TauCeti.IntegerLattice TauCeti.QTorus

universe w z

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d : ℕ)

local notation "A" => _root_.WittVector p (PreTilt B p)
local notation "Φ" => _root_.WittVector.frobeniusEquiv p (PreTilt B p)
local notation "𝔞" => wittRootIdeal p h.toricUnit
local notation "q" => h.toricRoot 0
local notation "F" => ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm Φ))

theorem toricRoot_frobenius : (Φ) ((q) : A) = (↑((q) ^ p) : A) := by
  rw [Units.val_pow_eq_pow_val, toricRoot_val]
  simp

/-- Coefficientwise inverse Frobenius from the shifted complex to the scalar pullback. -/
def toricLogFrobenius :
    h.toricShiftedLogComplex d ≅
      ((F).mapHomologicalComplex _).obj (h.toricLogComplex d) := by
  have := h.toricUnit_complete
  refine completedLogChangeIso ((q) ^ p) (q) (𝔞) (𝔞) (wittRootIdeal_fg p h.toricUnit)
    (Fin d) (Φ).symm ?_ (wittRootIdeal_fg p h.toricUnit) ?_ ?_
  · rw [h.toricIdeal_eq]
    exact inverse_frobenius_span_natCast_mu p ε
  · rw [h.toricIdeal_eq]
    exact frobenius_span_natCast_mu p ε
  · rw [← h.toricRoot_frobenius, RingEquiv.symm_apply_apply]

variable [IsDomain B]
  [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p (PreTilt B p)))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p (PreTilt B p)))]

local notation "K" => Functor.obj (DerivedCategory.principalDecalage (toricMu_regular h))
  (toricDerivedCochains h d)

/-- The derived Frobenius comparison for the algebraic continuous toric model. -/
def toricDerivedFrobenius :
    (F).mapDerivedCategory.obj (K) ≅
      (DerivedCategory.principalDecalage h.toricXiTilde_regular).obj (K) :=
  (F).mapDerivedCategory.mapIso (h.toricDerivedComparison d) ≪≫
    (F).mapDerivedCategoryFactors.app (h.toricLogComplex d) ≪≫
    DerivedCategory.Q.mapIso (h.toricLogFrobenius d).symm ≪≫
    (h.toricLogShift d).symm ≪≫
    (DerivedCategory.principalDecalage h.toricXiTilde_regular).mapIso
      (h.toricDerivedComparison d).symm

end PreTilt.IsPrimitiveRootSystem
