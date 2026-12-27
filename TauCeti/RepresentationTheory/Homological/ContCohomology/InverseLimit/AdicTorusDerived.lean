/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicTorusComparison
public import TauCeti.RingTheory.KoszulComplex.DerivedComplete

/-!
# Derived logarithmic q-de Rham model of the p-adic torus action

Take the derived inverse limit of the continuous complexes of the adic
reductions, then apply derived décalage. For the completed Laurent algebra
with its coordinate dilation action this is the logarithmic q-complex.
Both the input and the result are derived complete for the defining ideal.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory TopRep AddMonoidAlgebra QTorus

universe w z

variable {p : ℕ} [Fact p.Prime] (d : ℕ)
  {R : Type} [CommRing R] {I : Ideal R} [IsAdicComplete I R]
  [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I) (hI : I.FG)
  (hr : IsRegular ((q : R) - 1))
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "X" => adicTorus ht hp hq (Fin d)
local notation "hX" => continuous_adicTorus ht hp hq (Fin d) hI
local notation "hreg" => adicTorus_regular d ht hp hq hr
local notation "Q" => DerivedCategory.Q
local notation "η" => DerivedCategory.principalDecalage hr

/-- The derived limit of continuous cochains on the reduced q-tori. -/
abbrev torusDerivedCochains := derivedAdicCochains I (X) rfl (hX)

/-- The derived comparison represented by alternating evaluation on the regular model. -/
def torusDerivedComparison :
    (η).obj (torusDerivedCochains d ht hp hq hI) ≅
      (Q).obj (completedLogComplex I q (Fin d)) := by
  have : IsAdicComplete I (X).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
  have : IsIso ((Q).map (adicTorusComparison d ht hp hq hI hr)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (quasiIso_adicTorusComparison d ht hp hq hI hr)
  exact derivedAdicDecalageIso I (X) rfl (hX) hr (hreg) ≪≫
    asIso ((Q).map (adicTorusComparison d ht hp hq hI hr))

@[reassoc]
theorem torusDerivedComparison_hom :
    let _ : IsAdicComplete I (X).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
    (η).map (derivedAdicCochainsIso I (X) rfl (hX)).hom ≫
        (torusDerivedComparison d ht hp hq hI hr).hom =
      (DerivedCategory.principalDecalageQIso hr
        (regular_continuousCochains_extend (hX) (hreg))).hom ≫
        (Q).map (adicTorusComparison d ht hp hq hI hr) := by
  intro
  rw [torusDerivedComparison, Iso.trans_hom, asIso_hom]
  exact derivedAdicDecalageIso_hom_assoc I (X) rfl (hX) hr (hreg) _

theorem derivedComplete_torusDerivedCochains :
    derivedComplete I (torusDerivedCochains d ht hp hq hI) := by
  have : IsAdicComplete I (X).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
  rw [(derivedComplete I).prop_iff_of_iso
    (adicDerivedLimitToKoszul p d I (Ideal.le_radical hp) (X) rfl (hX))]
  exact derivedComplete_koszulCochainComplex IsDerivedComplete.of_isAdicComplete _ _

theorem derivedComplete_torusDerivedDecalage :
    derivedComplete I ((η).obj (torusDerivedCochains d ht hp hq hI)) := by
  have : IsAdicComplete I (I.extendedIdealCompletion (AddMonoidAlgebra R (Fin d → ℤ))) :=
    Ideal.isAdicComplete_extendedIdealCompletion I hI
  rw [(derivedComplete I).prop_iff_of_iso (torusDerivedComparison d ht hp hq hI hr)]
  exact derivedComplete_koszulCochainComplex IsDerivedComplete.of_isAdicComplete _ _

end TauCeti.IntegerLattice
