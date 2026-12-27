/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicTorusDerivative
public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicTorus
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicDerivedDecalage
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicDivided
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusComplex

/-!
# The continuous q-de Rham comparison on the completed split torus

For the p-adic dilation action the Koszul coordinate differences are
q minus one times the logarithmic q-derivatives. Alternating evaluation
therefore computes the décalage of the continuous complex. This works
over a complete adic ring with a finitely generated ideal containing p
and q minus one, with q minus one regular.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory TopRep Multiplicative AddMonoidAlgebra PadicInt QTorus

variable {p : ℕ} [Fact p.Prime] (d : ℕ)

theorem padicDirection_eq_single (i : Fin d) :
    padicDirection p d i = ofAdd (Pi.single i 1) := by
  unfold padicDirection directions
  change toPadic p d (ofAdd (Pi.basisFun ℤ (Fin d) i)) = _
  rw [Pi.basisFun_apply, toPadic_apply]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

variable {R : Type} [CommRing R] {I : Ideal R} [IsAdicComplete I R]
  [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I) (hI : I.FG)
  (hr : IsRegular ((q : R) - 1))

local notation "X" => adicTorus ht hp hq (Fin d)
local notation "hX" => continuous_adicTorus ht hp hq (Fin d) hI
local notation "D" => adicLogDerivative I q (ι := Fin d)

theorem differences_adicTorus (i : Fin d) :
    differences p d (X) i = ((q : R) - 1) • (D) i := by
  apply LinearMap.ext
  intro x
  rw [differences, padicDirection_eq_single]
  exact adicTorus_difference ht hp hq i x

include hr in
theorem adicTorus_regular : IsSMulRegular (X).V ((q : R) - 1) :=
  isSMulRegular_completed I hr.left

local notation "hreg" => adicTorus_regular d ht hp hq hr
local notation "E" => continuousDecalage (hX) (hreg)

/-- Signed evaluation on the continuous décalage, with values in logarithmic q-forms. -/
def adicTorusComparison : (E) ⟶ completedLogComplex I q (Fin d) :=
  continuousDividedMap p d (X) (hX) (hreg) (D)
    (fun i j _ ↦ adicLogDerivative_commute I q i j) (differences_adicTorus d ht hp hq)

theorem quasiIso_adicTorusComparison : QuasiIso (adicTorusComparison d ht hp hq hI hr) := by
  have : IsAdicComplete I (X).V :=
    Ideal.isAdicComplete_extendedIdealCompletion I hI
  exact quasiIso_continuousDividedMap_adic p d (X) (hX) (hreg) (D)
    (fun i j _ ↦ adicLogDerivative_commute I q i j) (differences_adicTorus d ht hp hq)
    I (Ideal.le_radical hp) rfl

theorem adicTorusComparison_apply (n : ℕ) (x : (E).X (n : ℤ)) (J : Finset (Fin d)) :
    ((adicTorusComparison d ht hp hq hI hr).f (n : ℤ) x).val J =
      alternatingEval (padicDirection p d) n
        ((continuousCochainsIntXIso (X) (hX) n).hom x.val) J :=
  continuousDividedMap_apply p d (X) (hX) (hreg) (D)
    (fun i j _ ↦ adicLogDerivative_commute I q i j) (differences_adicTorus d ht hp hq) n x J

end TauCeti.IntegerLattice
