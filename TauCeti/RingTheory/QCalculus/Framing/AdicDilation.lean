/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebraRestriction
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusComplex
public import TauCeti.RingTheory.KoszulComplex.DividedRetraction

/-!
# Dilation on completed logarithmic q-complexes

Substitution of the p-th powers of the coordinates scales logarithmic
differentials by the q-integer of p. Restricting coefficients to the
p-divisible weights gives a retraction with the same scaling factor.
-/

public noncomputable section

namespace TauCeti.QTorus

open AddMonoidAlgebra QCrys CategoryTheory

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
  (q : Rˣ) (p : ℕ) (ι : Type*)

/-- Multiplication by p on all exponents. -/
def scaleExponent : (ι → ℤ) →+ (ι → ℤ) :=
  DistribSMul.toAddMonoidHom _ p

theorem scaleExponent_apply (m : ι → ℤ) (i : ι) :
    scaleExponent p ι m i = (p : ℤ) * m i := by
  simp [scaleExponent]

theorem scaleExponent_injective (hp : p ≠ 0) : Function.Injective (scaleExponent p ι) := by
  intro x y e
  funext i
  have h := congrFun e i
  rw [scaleExponent_apply, scaleExponent_apply] at h
  exact mul_left_cancel₀ (by exact_mod_cast hp) h

local notation "B" => I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))
local notation "E" => scaleExponent p ι
local notation "a" => laurentQInteger q (p : ℤ)

/-- Completed substitution of p-th powers of the coordinates. -/
def adicDilation : B →ₐ[R] B :=
  I.extendedIdealCompletionMap (mapDomainAlgHom R R E)

omit [IsAdicComplete I R] in
theorem adicDilation_apply (x : B) :
    adicDilation I p ι x = I.extendedIdealCompletionMap (mapDomainAlgHom R R E) x := (rfl)

variable (hp : p ≠ 0)

include hp in
theorem adicLogDerivative_dilation (i : ι) (x : B) :
    adicLogDerivative I q i (adicDilation I p ι x) =
      (a) • adicDilation I p ι (adicLogDerivative I (q ^ p) i x) := by
  apply completedCoeff_ext I
  intro m
  rw [completedCoeff_adicLogDerivative, map_smul, smul_eq_mul]
  unfold adicDilation
  by_cases hm : m ∈ Set.range E
  · obtain ⟨z, rfl⟩ := hm
    rw [completedCoeff_mapDomain I E (scaleExponent_injective p ι hp),
      completedCoeff_mapDomain I E (scaleExponent_injective p ι hp),
      completedCoeff_adicLogDerivative, scaleExponent_apply, laurentQInteger_mul,
      zpow_natCast, mul_assoc]
  · rw [completedCoeff_mapDomain_of_notMem I E hm, completedCoeff_mapDomain_of_notMem I E hm,
      mul_zero, mul_zero]

local notation "V" => completedRestriction I E (scaleExponent_injective p ι hp)

theorem restriction_adicLogDerivative (i : ι) (x : B) :
    (V) (adicLogDerivative I q i x) = (a) • adicLogDerivative I (q ^ p) i ((V) x) := by
  apply completedCoeff_ext I
  intro m
  rw [completedCoeff_restriction, completedCoeff_adicLogDerivative, map_smul, smul_eq_mul,
    completedCoeff_adicLogDerivative, completedCoeff_restriction, scaleExponent_apply,
    laurentQInteger_mul, zpow_natCast, mul_assoc]

variable [LinearOrder ι] (ha : IsSMulRegular R (laurentQInteger q (p : ℤ)))

local notation "H" => isSMulRegular_koszulCochainComplex_X (adicLogDerivative I q (ι := ι))
  (fun i j _ ↦ adicLogDerivative_commute I q i j) (isSMulRegular_completed I ha)

/-- The divided cochain map, acting by substitution on each component of a form. -/
def adicDilationMap (hp : p ≠ 0) :
    completedLogComplex I (q ^ p) ι ⟶ (completedLogComplex I q ι).principalDecalage (a) (H) :=
  koszulPrincipalDecalageLift (fun i j _ ↦ adicLogDerivative_commute I (q ^ p) i j)
    (fun i j _ ↦ adicLogDerivative_commute I q i j) (isSMulRegular_completed I ha)
    (adicDilation I p ι).toLinearMap (adicLogDerivative_dilation I q p ι hp)

theorem adicDilationMap_eq :
    adicDilationMap I q p ι ha hp =
      koszulPrincipalDecalageLift (fun i j _ ↦ adicLogDerivative_commute I (q ^ p) i j)
        (fun i j _ ↦ adicLogDerivative_commute I q i j) (isSMulRegular_completed I ha)
        (adicDilation I p ι).toLinearMap (adicLogDerivative_dilation I q p ι hp) := (rfl)

theorem adicDilationMap_apply (n : ℤ) (x : (completedLogComplex I (q ^ p) ι).X n)
    (J : Finset ι) :
    ((adicDilationMap I q p ι ha hp).f n x).val.val J = adicDilation I p ι (x.val J) := by
  erw [adicDilationMap, koszulPrincipalDecalageLift_f_apply]
  rfl

theorem completedCoeff_adicDilationMap (n : ℤ) (x : (completedLogComplex I (q ^ p) ι).X n)
    (J : Finset ι) (m : ι → ℤ) :
    completedCoeff I (E m) (((adicDilationMap I q p ι ha hp).f n x).val.val J) =
      completedCoeff I m (x.val J) := by
  rw [adicDilationMap_apply, adicDilation]
  exact completedCoeff_mapDomain I E (scaleExponent_injective p ι hp) m _

end TauCeti.QTorus
