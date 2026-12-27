/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LaurentWeight

/-!
# The integral exponent lattice in the Laurent tower

The ordinary integer exponent lattice is equivalent to the subtype of fractional
weights whose numerators vanish modulo their chosen common denominator.
-/

public section

namespace PadicInt

variable (p : ℕ) (ι : Type*)

local notation "L[" m "]" => Localization.Away (m : ℤ)

/-- Include integral exponents in the exponent group of the Laurent tower. -/
def integralExponent : (ι → ℤ) →+ (ι → L[p]) where
  toFun z i := algebraMap ℤ L[p] (z i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem integralExponent_apply (z : ι → ℤ) (i : ι) :
    integralExponent p ι z i = algebraMap ℤ L[p] (z i) := (rfl)

variable [Fact p.Prime]

theorem integralExponent_injective : Function.Injective (integralExponent p ι) := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  intro z w h
  funext i
  exact IsLocalization.injective L[p] (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
    (congrFun h i)

variable [Finite ι]

/-- A parametrization of the zero-residue exponents by integral vectors. -/
noncomputable def integralExponentEquiv :
    (ι → ℤ) ≃ {x : ι → L[p] // (LaurentWeightPresentation.choose x).residue = 0} := by
  refine Equiv.ofBijective (fun z ↦ ⟨integralExponent p ι z,
    (LaurentWeightPresentation.residue_eq_zero_iff _).mpr ⟨z, fun _ ↦ rfl⟩⟩) ⟨?_, ?_⟩
  · exact fun _ _ h ↦ integralExponent_injective p ι (congrArg Subtype.val h)
  · intro x
    obtain ⟨z, hz⟩ := (LaurentWeightPresentation.choose x.val).residue_eq_zero_iff.mp x.property
    exact ⟨z, Subtype.ext (funext hz)⟩

theorem integralExponentEquiv_val (z : ι → ℤ) :
    (integralExponentEquiv p ι z).val = integralExponent p ι z := (rfl)

end PadicInt
