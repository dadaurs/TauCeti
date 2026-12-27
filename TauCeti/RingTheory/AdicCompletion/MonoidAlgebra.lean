/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.FilteredMap
public import TauCeti.RingTheory.AdicCompletion.DirectSumMap
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import Mathlib.Algebra.MonoidAlgebra.ToDirectSum

/-!
# Coefficients of completed monoid algebras

An algebra completed along an extended ideal has completed direct sum coordinates
when it is a monoid algebra. In these coordinates character twists act diagonally.
-/

public noncomputable section

namespace AddMonoidAlgebra

open DirectSum Multiplicative

variable {R M : Type*} [CommRing R] [AddMonoid M] (I : Ideal R)

/-- Linear form of the coefficient equivalence, independent of decidability data. -/
def coefficientEquiv : AddMonoidAlgebra R M ≃ₗ[R] ⨁ _ : M, R := by
  classical
  exact (addMonoidAlgebraAlgEquivDirectSum (R := R)).toLinearEquiv

theorem coefficientEquiv_apply (a : AddMonoidAlgebra R M) :
    coefficientEquiv a = a.toDirectSum := (rfl)

/-- Completed coefficient expansion. -/
def completedCoefficientEquiv :
    I.extendedIdealCompletion (AddMonoidAlgebra R M) ≃ₗ[R] AdicCompletion I (⨁ _ : M, R) :=
  I.extendedIdealCompletionEquiv.symm.trans
    ((AdicCompletion.congr I coefficientEquiv).restrictScalars R)

theorem completedCoefficientEquiv_apply (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedCoefficientEquiv I x =
      AdicCompletion.map I (coefficientEquiv (M := M) (R := R)).toLinearMap
        (I.extendedIdealCompletionEquiv.symm x) :=
  AdicCompletion.congr_apply I (coefficientEquiv (M := M) (R := R)) _

theorem completedCoefficientEquiv_of (a : AddMonoidAlgebra R M) :
    completedCoefficientEquiv I (I.extendedIdealToCompletionₐ _ a) =
      AdicCompletion.of I _ a.toDirectSum := by
  rw [completedCoefficientEquiv_apply, ← Ideal.extendedIdealCompletionEquiv_of,
    LinearEquiv.symm_apply_apply, AdicCompletion.map_of]
  rfl

/-- The completed twist acts by multiplication by the character in every weight. -/
theorem completedCoefficientEquiv_twist (χ : Multiplicative M →* R)
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedCoefficientEquiv I (I.extendedIdealCompletionMap (charTwistAlgHom χ) x) =
      adicLmap I (fun m ↦ LinearMap.mul R R (χ (ofAdd m))) (completedCoefficientEquiv I x) := by
  have he : coefficientEquiv.toLinearMap.comp (charTwistAlgHom χ).toLinearMap =
      (lmap (fun m ↦ LinearMap.mul R R (χ (ofAdd m)))).comp coefficientEquiv.toLinearMap := by
    apply LinearMap.ext
    intro a
    exact ext_component R (fun m ↦ coeff_charTwistAlgHom χ a m)
  rw [completedCoefficientEquiv_apply, I.extendedIdealCompletionEquiv_symm_map,
    completedCoefficientEquiv_apply, adicLmap_apply,
    AdicCompletion.map_comp_apply, AdicCompletion.map_comp_apply, he]

variable [IsAdicComplete I R]

/-- The coefficient at a single monomial in a completed expansion. -/
def completedCoeff (m : M) :
    I.extendedIdealCompletion (AddMonoidAlgebra R M) →ₗ[R] R :=
  (adicCoord I (fun _ : M ↦ R) m).comp (completedCoefficientEquiv I).toLinearMap

theorem completedCoeff_apply (m : M) (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedCoeff I m x = adicCoord I (fun _ : M ↦ R) m (completedCoefficientEquiv I x) := (rfl)

theorem completedCoeff_of (m : M) (a : AddMonoidAlgebra R M) :
    completedCoeff I m (I.extendedIdealToCompletionₐ _ a) = a.coeff m := by
  simp only [completedCoeff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    completedCoefficientEquiv_of, adicCoord_of]
  rfl

theorem completedCoeff_ext {x y : I.extendedIdealCompletion (AddMonoidAlgebra R M)}
    (h : ∀ m, completedCoeff I m x = completedCoeff I m y) : x = y :=
  (completedCoefficientEquiv I).injective (adicCoord_ext I (fun _ : M ↦ R) h)

theorem completedCoeff_twist (χ : Multiplicative M →* R)
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) (m : M) :
    completedCoeff I m (I.extendedIdealCompletionMap (charTwistAlgHom χ) x) =
      χ (ofAdd m) * completedCoeff I m x := by
  simp only [completedCoeff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    completedCoefficientEquiv_twist, adicCoord_adicLmap]
  rfl

end AddMonoidAlgebra
