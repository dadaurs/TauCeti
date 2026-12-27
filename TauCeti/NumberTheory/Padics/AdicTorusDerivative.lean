/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicTorus
public import TauCeti.RingTheory.AdicCompletion.LaurentDiagonal

/-!
# The logarithmic difference equation on the completed q-torus

Translation by a p-adic coordinate generator minus the identity is
q minus one times logarithmic q-differentiation. When q minus one is
regular, cancellation gives the twisted product rule.
-/

public noncomputable section

namespace PadicInt

open AddMonoidAlgebra Multiplicative TauCeti.QCrys

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I) {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Ω" => I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))

theorem adicTorus_difference (i : ι) (x : Ω) :
    completedAdicTorusAction ht hp hq (ofAdd (Pi.single i 1)) x - x =
      ((q : R) - 1) • adicLogDerivative I q i x := by
  apply completedCoeff_ext I
  intro m
  rw [map_sub, map_smul, completedCoeff_adicTorusAction_single, completedCoeff_adicLogDerivative,
    smul_eq_mul, ← mul_assoc, sub_one_mul_laurentQInteger, sub_mul, one_mul]

theorem adicTorus_logDerivative_mul (h : IsSMulRegular R ((q : R) - 1)) (i : ι) (x y : Ω) :
    adicLogDerivative I q i (x * y) =
      adicLogDerivative I q i x * y +
        completedAdicTorusAction ht hp hq (ofAdd (Pi.single i 1)) x *
          adicLogDerivative I q i y := by
  apply isSMulRegular_completed I h
  dsimp only
  rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← adicTorus_difference ht hp hq,
    ← adicTorus_difference ht hp hq, ← adicTorus_difference ht hp hq, map_mul, sub_mul, mul_sub]
  abel

omit [DecidableEq ι] in
theorem adicTorus_logDerivative_comm (g : Multiplicative (ι → ℤ_[p])) (i : ι) (x : Ω) :
    adicLogDerivative I q i (completedAdicTorusAction ht hp hq g x) =
      completedAdicTorusAction ht hp hq g (adicLogDerivative I q i x) := by
  apply completedCoeff_ext I
  intro m
  rw [completedCoeff_adicLogDerivative, completedCoeff_adicTorusAction,
    completedCoeff_adicTorusAction, completedCoeff_adicLogDerivative, mul_left_comm]

end PadicInt
