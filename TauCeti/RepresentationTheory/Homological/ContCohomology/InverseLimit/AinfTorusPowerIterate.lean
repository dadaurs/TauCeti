/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusPowerCoefficients

/-!
# Iteration on the integral toric complex

The explicitly weighted semilinear map for p^r is the r-fold iterate
of the first Frobenius, including in negative and out-of-range degrees.
-/

public noncomputable section

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory TauCeti TauCeti.Perfectoid TauCeti.QTorus AddMonoidAlgebra

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d r : ℕ) [IsDomain B]

local notation "Φ" => _root_.WittVector.frobeniusEquiv p (PreTilt B p)
local notation "𝔞" => PadicInt.wittRootIdeal p h.toricUnit
local notation "L" => h.toricLogComplex d
local notation "E" t:max => scaleExponent (p ^ (t : ℕ)) (Fin d)

theorem toricPower_zero (i : ℤ) (x : (L).X i) : h.toricPower d 0 i x = x := by
  have := h.toricUnit_complete
  apply Subtype.ext
  funext J
  apply completedCoeff_ext (𝔞)
  intro m
  have e : (E 0) m = m := by ext; simp [scaleExponent_apply]
  have a := h.toricPower_coeff d 0 i x J m
  rw [e, xiTildeLevel_zero, one_pow, one_mul, pow_zero] at a
  exact a

theorem toricPower_succ (i : ℤ) (x : (L).X i) :
    h.toricPower d (r + 1) i x = h.toricPower d 1 i (h.toricPower d r i x) := by
  have := h.toricUnit_complete
  have e (m : Fin d → ℤ) : (E (r + 1)) m = (E 1) ((E r) m) := by
    ext j
    simp only [scaleExponent_apply, pow_succ', pow_zero, mul_one, Nat.cast_mul, mul_assoc]
  apply Subtype.ext
  funext J
  apply completedCoeff_ext (𝔞)
  intro m
  by_cases hm : m ∈ Set.range (E (r + 1))
  · obtain ⟨z, rfl⟩ := hm
    rw [toricPower_coeff, e, toricPower_coeff, toricPower_coeff, pow_one, map_mul,
      map_pow, xiTildeLevel_succ', xiTildeLevel_one, xiTilde_eq, mul_pow, pow_succ']
    rw [mul_comm (_ ^ i.toNat), mul_assoc]
    rfl
  rw [toricPower_coeff_of_notMem _ _ _ _ _ _ _ hm]
  by_cases hn : m ∈ Set.range (E 1)
  · obtain ⟨z, rfl⟩ := hn
    have hz : z ∉ Set.range (E r) := by
      rintro ⟨y, rfl⟩
      exact hm ⟨y, e y⟩
    rw [toricPower_coeff, toricPower_coeff_of_notMem _ _ _ _ _ _ _ hz, map_zero, mul_zero]
  · rw [toricPower_coeff_of_notMem _ _ _ _ _ _ _ hn]

theorem toricPower_eq_iterate (i : ℤ) :
    h.toricPower d r i = (h.toricPower d 1 i)^[r] := by
  funext x
  induction r with
  | zero => exact h.toricPower_zero d i x
  | succ r ih => rw [toricPower_succ, ih, Function.iterate_succ_apply']

end PreTilt.IsPrimitiveRootSystem
