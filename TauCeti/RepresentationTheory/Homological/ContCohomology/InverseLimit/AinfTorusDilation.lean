/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusLevelMap
public import TauCeti.RingTheory.QCalculus.Framing.AdicLogFrobenius

/-!
# The explicit divided Frobenius on the integral A_inf model

Identify the signed q-integer of p^r with the cyclotomic product period.
In the corresponding divided complex, the comparison is given by direct
substitution of p^r-th powers on the coefficients of every form.
-/

public noncomputable section

namespace TauCeti.QTorus

open CategoryTheory QCrys AddMonoidAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
  (ι : Type*) [LinearOrder ι] (q : Rˣ) (m : ℕ) (hm : m ≠ 0) {a : R}
  (ha : IsSMulRegular R a)

local notation "H" => isSMulRegular_koszulCochainComplex_X (adicLogDerivative I q (ι := ι))
  (fun i j _ ↦ adicLogDerivative_commute I q i j) (AddMonoidAlgebra.isSMulRegular_completed I ha)

/-- Write the divided substitution at a specified representative of the parameter. -/
def adicDilationAt (hm : m ≠ 0) (e : laurentQInteger q m = a) :
    completedLogComplex I (q ^ m) ι ⟶ (completedLogComplex I q ι).principalDecalage a (H) := by
  subst a
  exact adicDilationMap I q m ι ha hm

variable (e : laurentQInteger q m = a)

theorem adicDilationAt_apply (i : ℤ) (x : (completedLogComplex I (q ^ m) ι).X i)
    (J : Finset ι) :
    ((adicDilationAt I ι q m ha hm e).f i x).val.val J = adicDilation I m ι (x.val J) := by
  subst a
  exact adicDilationMap_apply I q m ι hm ha i x J

theorem quasiIso_adicDilationAt
    (h : QuasiIso (adicDilationMap I q m ι (e.symm ▸ ha) hm)) :
    QuasiIso (adicDilationAt I ι q m ha hm e) := by
  subst a
  exact h

end TauCeti.QTorus

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory PadicInt TauCeti TauCeti.Perfectoid TauCeti.QTorus TauCeti.QCrys

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d r : ℕ) [IsDomain B]

local notation "A" => _root_.WittVector p (PreTilt B p)
local notation "𝔞" => wittRootIdeal p h.toricUnit
local notation "q" => h.toricRoot 0

theorem toricRoot_qInteger_level :
    laurentQInteger (q) (↑(p ^ r) : ℤ) = xiTildeLevel p ε r := by
  have hr : IsRegular ((q : A) - 1) := by rw [h.toricRoot_sub_one]; exact h.toricMu_regular
  apply hr.left
  change ((q : A) - 1) * _ = ((q : A) - 1) * _
  rw [sub_one_mul_laurentQInteger, zpow_natCast, toricRoot_mul_xiTildeLevel]

/-- The explicit divided p^r-th power substitution on the integral logarithmic model. -/
def toricDilation : h.toricLevelLogComplex d r ⟶
    (h.toricLogComplex d).principalDecalage (xiTildeLevel p ε r)
      (h.toricLogComplex_level_regular d r) := by
  have := h.toricUnit_complete
  exact adicDilationAt (𝔞) (Fin d) (q) (p ^ r) (h.toricXiTildeLevel_regular r).left
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (h.toricRoot_qInteger_level r)

theorem quasiIso_toricDilation : QuasiIso (h.toricDilation d r) := by
  have := h.toricUnit_complete
  have hp : (p : A) ∈ 𝔞 := by rw [h.toricIdeal_eq]; exact Ideal.subset_span (by simp)
  have hq : (q : A) - 1 ∈ 𝔞 := by
    rw [h.toricIdeal_eq, h.toricRoot_sub_one]
    exact Ideal.subset_span (by simp)
  unfold toricDilation
  apply quasiIso_adicDilationAt
  exact quasiIso_adicDilationMap_pow hp hq (Fin d) r _

theorem toricDilation_apply (i : ℤ) (x : (h.toricLevelLogComplex d r).X i)
    (J : Finset (Fin d)) :
    ((h.toricDilation d r).f i x).val.val J = adicDilation (𝔞) (p ^ r) (Fin d) (x.val J) := by
  have := h.toricUnit_complete
  exact adicDilationAt_apply (𝔞) (Fin d) (q) (p ^ r)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (h.toricXiTildeLevel_regular r).left
    (h.toricRoot_qInteger_level r) i x J

/-- The weighted substitution on ordinary logarithmic forms. -/
def toricLogPowerMap : h.toricLevelLogComplex d r ⟶ h.toricLogComplex d :=
  h.toricDilation d r ≫ CochainComplex.principalDecalageComparison
    (h.toricLogComplex_level_regular d r) (h.isZero_toricLogComplex_X d)

theorem toricLogPowerMap_eq :
    h.toricLogPowerMap d r = h.toricDilation d r ≫ CochainComplex.principalDecalageComparison
      (h.toricLogComplex_level_regular d r) (h.isZero_toricLogComplex_X d) := (rfl)

theorem toricLogPowerMap_apply (i : ℤ) (x : (h.toricLevelLogComplex d r).X i)
    (J : Finset (Fin d)) :
    ((h.toricLogPowerMap d r).f i x).val J =
      xiTildeLevel p ε r ^ i.toNat • adicDilation (𝔞) (p ^ r) (Fin d) (x.val J) := by
  rw [toricLogPowerMap, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  erw [CochainComplex.principalDecalageComparison_f_apply]
  change xiTildeLevel p ε r ^ i.toNat • (((h.toricDilation d r).f i x).val.val J) = _
  rw [toricDilation_apply]

end PreTilt.IsPrimitiveRootSystem
