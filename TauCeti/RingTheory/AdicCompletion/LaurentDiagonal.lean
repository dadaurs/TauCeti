/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.LaurentQInteger
public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebra

/-!
# Logarithmic q-differentiation on completed Laurent series

The signed q-integers act diagonally on completed expansions, without
any bound on the exponents. This constructs commuting operators also in
the specialization q = 1.
-/

public noncomputable section

namespace AddMonoidAlgebra

open DirectSum TauCeti.QCrys

variable {R M : Type*} [CommRing R] [AddMonoid M] (I : Ideal R)

local notation "Ω" => I.extendedIdealCompletion (AddMonoidAlgebra R M)

/-- The operator multiplying each completed coefficient by a weight. -/
def completedDiagonal (w : M → R) : Module.End R Ω :=
  (completedCoefficientEquiv I).symm.toLinearMap ∘ₗ
    adicLmap I (fun m ↦ LinearMap.mul R R (w m)) ∘ₗ (completedCoefficientEquiv I).toLinearMap

variable [IsAdicComplete I R]

theorem completedCoeff_completedDiagonal (w : M → R) (x : Ω) (m : M) :
    completedCoeff I m (completedDiagonal I w x) = w m * completedCoeff I m x := by
  rw [completedCoeff_apply, completedCoeff_apply]
  simp only [completedDiagonal, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, adicCoord_adicLmap]
  rfl

theorem completedDiagonal_commute (w v : M → R) :
    Commute (completedDiagonal I w) (completedDiagonal I v) := by
  apply LinearMap.ext
  intro x
  apply completedCoeff_ext I
  intro m
  simp only [mul_apply_eq_comp, completedCoeff_completedDiagonal, mul_left_comm (w m)]

theorem completedDiagonal_single (w : M → R) (m : M) (r : R) :
    completedDiagonal I w (I.extendedIdealToCompletionₐ _ (single m r)) =
      I.extendedIdealToCompletionₐ _ (single m (w m * r)) := by
  classical
  apply completedCoeff_ext I
  intro j
  rw [completedCoeff_completedDiagonal, completedCoeff_of, completedCoeff_of]
  by_cases h : m = j <;> simp [coeff_single, h]

theorem isSMulRegular_completed {a : R} (ha : IsSMulRegular R a) :
    IsSMulRegular Ω a := by
  intro x y h
  apply completedCoeff_ext I
  intro m
  apply ha
  change a • x = a • y at h
  change a • completedCoeff I m x = a • completedCoeff I m y
  rw [← map_smul, ← map_smul, h]

variable {ι : Type*} (q : Rˣ)

local notation "B" => I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))

/-- Logarithmic q-differentiation with respect to a torus coordinate. -/
def adicLogDerivative (i : ι) : Module.End R B :=
  completedDiagonal I (fun m ↦ laurentQInteger q (m i))

theorem completedCoeff_adicLogDerivative (i : ι) (x : B) (m : ι → ℤ) :
    completedCoeff I m (adicLogDerivative I q i x) =
      laurentQInteger q (m i) * completedCoeff I m x :=
  completedCoeff_completedDiagonal I _ x m

theorem adicLogDerivative_single (i : ι) (m : ι → ℤ) (r : R) :
    adicLogDerivative I q i (I.extendedIdealToCompletionₐ _ (single m r)) =
      I.extendedIdealToCompletionₐ _ (single m (laurentQInteger q (m i) * r)) :=
  completedDiagonal_single I _ m r

theorem adicLogDerivative_commute (i j : ι) :
    Commute (adicLogDerivative I q i) (adicLogDerivative I q j) :=
  completedDiagonal_commute I _ _

end AddMonoidAlgebra
