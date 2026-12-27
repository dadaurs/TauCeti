/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicRootComparison
public import TauCeti.RingTheory.KoszulComplex.DerivedComplete

/-!
# Derived logarithmic q-de Rham model of the completed root tower

Take the derived inverse limit of the continuous complexes of the adic
reductions, then apply derived décalage. For the completed Laurent algebra
with all p-power roots of the variables this is the integral logarithmic
q-complex, with no fractional exponents remaining.
Both the input and the result are derived complete for the defining ideal.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory TopRep AddMonoidAlgebra QTorus

universe w z

variable {p : ℕ} [Fact p.Prime] (d : ℕ)
  {R : Type} [CommRing R] {I : Ideal R} [IsAdicComplete I R]
  [t : TopologicalSpace R] (u : PadicInt.AdicRoots p I) (ht : t = I.adicTopology)
  (hI : I.FG) [T2Space R]
  (hr : IsRegular ((u.q 0 : R) - 1))
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "X" => adicRootTorus u ht hI (Fin d)
local notation "hX" => continuous_adicRootTorus u ht hI (Fin d)
local notation "hreg" => adicRootTorus_regular d u ht hI hr
local notation "Q" => DerivedCategory.Q
local notation "η" => DerivedCategory.principalDecalage hr

/-- The derived limit of continuous cochains on the reduced root tower. -/
abbrev rootDerivedCochains := derivedAdicCochains I (X) rfl (hX)

/-- The derived comparison represented by alternating evaluation on the regular model. -/
def rootDerivedComparison :
    (η).obj (rootDerivedCochains d u ht hI) ≅
      (Q).obj (completedLogComplex I (u.q 0) (Fin d)) := by
  have : IsAdicComplete I (X).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
  have : IsIso ((Q).map (adicRootComparison d u ht hI hr)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (quasiIso_adicRootComparison d u ht hI hr)
  exact derivedAdicDecalageIso I (X) rfl (hX) hr (hreg) ≪≫
    asIso ((Q).map (adicRootComparison d u ht hI hr))

@[reassoc]
theorem rootDerivedComparison_hom :
    let _ : IsAdicComplete I (X).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
    (η).map (derivedAdicCochainsIso I (X) rfl (hX)).hom ≫
        (rootDerivedComparison d u ht hI hr).hom =
      (DerivedCategory.principalDecalageQIso hr
        (regular_continuousCochains_extend (hX) (hreg))).hom ≫
        (Q).map (adicRootComparison d u ht hI hr) := by
  intro
  rw [rootDerivedComparison, Iso.trans_hom, asIso_hom]
  exact derivedAdicDecalageIso_hom_assoc I (X) rfl (hX) hr (hreg) _

theorem derivedComplete_rootDerivedCochains :
    derivedComplete I (rootDerivedCochains d u ht hI) := by
  have : IsAdicComplete I (X).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
  rw [(derivedComplete I).prop_iff_of_iso
    (adicDerivedLimitToKoszul p d I (Ideal.le_radical u.prime_mem) (X) rfl (hX))]
  exact derivedComplete_koszulCochainComplex IsDerivedComplete.of_isAdicComplete _ _

theorem derivedComplete_rootDerivedDecalage :
    derivedComplete I ((η).obj (rootDerivedCochains d u ht hI)) := by
  have : IsAdicComplete I (I.extendedIdealCompletion (AddMonoidAlgebra R (Fin d → ℤ))) :=
    Ideal.isAdicComplete_extendedIdealCompletion I hI
  rw [(derivedComplete I).prop_iff_of_iso (rootDerivedComparison d u ht hI hr)]
  exact derivedComplete_koszulCochainComplex IsDerivedComplete.of_isAdicComplete _ _

end TauCeti.IntegerLattice
