/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.WittAdicRoots
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicRootDerived

/-!
# A continuous q-de Rham calculation over Witt vectors

Put q = [ε] and μ = q − 1 over a perfect domain in characteristic p.
The topology is the (p, μ)-adic topology. The continuous cochains of the
completed root tower, formed by derived inverse limit of the reductions,
give the integral logarithmic q-complex after derived décalage by μ.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory PadicInt QTorus

universe w z

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {S : Type} [CommRing S] [CharP S p]
  [PerfectRing S p] (ε : Sˣ) [IsAdicComplete (Ideal.span {(ε : S) - 1}) S]

local notation "A" => _root_.WittVector p S
local notation "𝔞" => wittRootIdeal p ε
local notation "u" => wittAdicRoots p ε
local notation "hI" => wittRootIdeal_fg p ε

variable [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p S))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p S))]

/-- The derived continuous complex of the Witt torus with all p-power roots. -/
abbrev wittRootCochains : DerivedCategory (ModuleCat.{0} A) := by
  let _ := (𝔞).adicTopology
  have : T2Space A := (IsAdic.isHausdorff_iff (I := 𝔞) rfl).mp inferInstance
  exact rootDerivedCochains d (u) rfl (hI)

theorem derivedComplete_wittRootCochains : derivedComplete (𝔞) (wittRootCochains p d ε) := by
  let _ := (𝔞).adicTopology
  have : T2Space A := (IsAdic.isHausdorff_iff (I := 𝔞) rfl).mp inferInstance
  exact derivedComplete_rootDerivedCochains d (u) rfl (hI)

variable [IsDomain S] (hε : (ε : S) ≠ 1)

/-- The comparison over Witt vectors with the Teichmüller parameter. -/
def wittRootComparison :
    (DerivedCategory.principalDecalage (wittAdicRoots_regular p ε hε)).obj
      (wittRootCochains p d ε) ≅
        DerivedCategory.Q.obj (completedLogComplex (𝔞) ((u).q 0) (Fin d)) := by
  let _ := (𝔞).adicTopology
  have : T2Space A := (IsAdic.isHausdorff_iff (I := 𝔞) rfl).mp inferInstance
  exact rootDerivedComparison d (u) rfl (hI) (wittAdicRoots_regular p ε hε)

theorem derivedComplete_wittRootDecalage :
    derivedComplete (𝔞) ((DerivedCategory.principalDecalage (wittAdicRoots_regular p ε hε)).obj
      (wittRootCochains p d ε)) := by
  let _ := (𝔞).adicTopology
  have : T2Space A := (IsAdic.isHausdorff_iff (I := 𝔞) rfl).mp inferInstance
  exact derivedComplete_rootDerivedDecalage d (u) rfl (hI) (wittAdicRoots_regular p ε hε)

end TauCeti.IntegerLattice
