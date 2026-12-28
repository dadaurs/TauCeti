/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusReduction

/-!
# Multiplication and transitions on finite monoid algebra reductions

Multiplication of two completed expansions reduces to ordinary convolution
of the corresponding finite Laurent polynomials. Reduction is compatible
with transition maps between successive quotient rings.
-/

public noncomputable section

namespace AddMonoidAlgebra

variable {R M : Type*} [CommRing R] [AddMonoid M] (I : Ideal R) [IsAdicComplete I R]
  (n : ℕ)

local notation "Ω" => I.extendedIdealCompletion (AddMonoidAlgebra R M)
local notation "σ" => Ideal.Quotient.mk (I ^ n)
local notation "ρ" => completedReduction (M := M) I n

theorem completedReduction_of_eq_map (a : AddMonoidAlgebra R M) :
    (ρ) (I.extendedIdealToCompletionₐ _ a) = mapRingHom M (σ) a := by
  ext m
  rw [coeff_mapRingHom, coeff_completedReduction, completedCoeff_of]

theorem completedReduction_one : (ρ) 1 = 1 := by
  simpa using completedReduction_of_eq_map I n (1 : AddMonoidAlgebra R M)

private theorem exists_same_reduction (x : Ω) :
    ∃ a : AddMonoidAlgebra R M, (ρ) x = (ρ) (I.extendedIdealToCompletionₐ _ a) := by
  obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective (σ) (map_zero _)
    (Ideal.Quotient.mk_surjective) ((ρ) x).coeff
  exact ⟨ofCoeff c, ((completedReduction_of I n _).trans (congrArg ofCoeff hc)).symm⟩

variable (hI : I.FG)
include hI

private theorem reduction_congr (f : Module.End R Ω) {x y : Ω} (h : (ρ) x = (ρ) y) :
    (ρ) (f x) = (ρ) (f y) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, completedReduction_eq_zero_iff I n hI]
  apply Submodule.smul_top_le_comap_smul_top (I ^ n) f
  rw [← completedReduction_eq_zero_iff I n hI, map_sub, h, sub_self]

theorem completedReduction_mul (x y : Ω) : (ρ) (x * y) = (ρ) x * (ρ) y := by
  obtain ⟨a, ha⟩ := exists_same_reduction I n x
  obtain ⟨b, hb⟩ := exists_same_reduction I n y
  refine (reduction_congr I n hI ((LinearMap.mul R Ω).flip y) ha).trans ?_
  refine (reduction_congr I n hI
    (LinearMap.mul R Ω (I.extendedIdealToCompletionₐ _ a)) hb).trans ?_
  change (ρ) (I.extendedIdealToCompletionₐ _ a * I.extendedIdealToCompletionₐ _ b) = _
  rw [← map_mul, ha, hb, completedReduction_of_eq_map, completedReduction_of_eq_map,
    completedReduction_of_eq_map, map_mul]

/-- Reduction as a ring map, with finite Laurent polynomials as target. -/
def completedReductionRingHom (hI : I.FG) : Ω →+* AddMonoidAlgebra (R ⧸ I ^ n) M where
  toFun := (ρ)
  map_add' := map_add (ρ)
  map_zero' := map_zero (ρ)
  map_one' := completedReduction_one I n
  map_mul' := completedReduction_mul I n hI

theorem completedReductionRingHom_apply (x : Ω) :
    completedReductionRingHom I n hI x = (ρ) x := (rfl)

omit hI in
theorem completedReduction_transition {m : ℕ} (hm : m ≤ n) (x : Ω) :
    mapRingHom M (Ideal.Quotient.factor (Ideal.pow_le_pow_right hm)) ((ρ) x) =
      completedReduction I m x := by
  ext t
  rw [coeff_mapRingHom, coeff_completedReduction, coeff_completedReduction,
    Ideal.Quotient.factor_mk]

end AddMonoidAlgebra
