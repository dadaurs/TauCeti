/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.Algebra.Homology.Single

/-!
# Contracting the alternating constant cochain complex

The cochain complex with a fixed term and alternating differentials zero
and identity retracts onto its zeroth term. The homotopy from the identity
to the projection followed by inclusion has identity components in each
positive degree.
-/

public noncomputable section

namespace CochainComplex

open CategoryTheory Limits HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] (A : C)

/-- The constant cochain complex with zero even and identity odd differentials. -/
abbrev alternatingConstant : CochainComplex C ℕ :=
  HomologicalComplex.alternatingConst A (φ := 0) (ψ := 𝟙 A) (by simp) (by simp)
    (fun _ _ h ↦ ComplexShape.up_nat_odd_add h)

omit [HasZeroObject C] in
theorem alternatingConstant_d (n : ℕ) :
    (alternatingConstant A).d n (n + 1) = if Even n then 0 else 𝟙 A := by
  simp [alternatingConstant]

/-- Projection onto the zeroth term. -/
def alternatingProjection : alternatingConstant A ⟶ (single₀ C).obj A :=
  (toSingle₀Equiv _ _).symm (𝟙 A)

/-- Inclusion of the zeroth term. -/
def alternatingInclusion : (single₀ C).obj A ⟶ alternatingConstant A :=
  (fromSingle₀Equiv _ _).symm ⟨𝟙 A, by simp⟩

@[simp]
theorem alternatingProjection_zero : (alternatingProjection A).f 0 = 𝟙 A :=
  toSingle₀Equiv_symm_apply_f_zero (C := alternatingConstant A) (𝟙 A)

@[simp]
theorem alternatingInclusion_zero : (alternatingInclusion A).f 0 = 𝟙 A :=
  fromSingle₀Equiv_symm_apply_f_zero (C := alternatingConstant A) (𝟙 A) (by simp)

@[simp]
theorem alternatingProjection_succ (n : ℕ) : (alternatingProjection A).f (n + 1) = 0 :=
  toSingle₀Equiv_symm_apply_f_succ (C := alternatingConstant A) (𝟙 A) n


theorem alternatingInclusion_projection :
    alternatingInclusion A ≫ alternatingProjection A = 𝟙 _ := by
  apply (toSingle₀Equiv _ _).injective
  change (alternatingInclusion A ≫ alternatingProjection A).f 0 = _
  rw [comp_f, alternatingInclusion_zero, alternatingProjection_zero]
  exact Category.id_comp (𝟙 A)

/-- The alternating complex contracts onto degree zero. -/
def alternatingContraction :
    Homotopy (𝟙 (alternatingConstant A)) (alternatingProjection A ≫ alternatingInclusion A) where
  hom i j := if j + 1 = i then 𝟙 A else 0
  zero i j h := ite_eq_right h
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl),
      prevD_nat, alternatingConstant_d]
    cases i with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, alternatingConstant_d]
      by_cases h : Even n <;>
        simp [h, Nat.even_add_one, -Nat.not_even_iff_odd]

/-- The alternating constant cochain complex is homotopy equivalent to its zeroth term. -/
def alternatingConstantHomotopyEquiv :
    HomotopyEquiv (alternatingConstant A) ((single₀ C).obj A) where
  hom := alternatingProjection A
  inv := alternatingInclusion A
  homotopyHomInvId := (alternatingContraction A).symm
  homotopyInvHomId := Homotopy.ofEq (alternatingInclusion_projection A)

end CochainComplex
