/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Derived
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageCycles
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.DerivedAdicKoszul

/-!
# Derived décalage after the derived limit of adic cochains

Take the derived limit before applying derived décalage. The regularity
hypothesis is imposed on the complete coefficient module, not on the
reductions, where the parameter may act nilpotently.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits Opposite TauCeti AdicQuotient

universe w z

variable {R G : Type} [CommRing R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (I : Ideal R) (M : TopRep.{0} R G) (ht : M.hV3 = I.adicModuleTopology M.V)
  (hM : Continuous fun q : G × M.V ↦ M.ρ q.1 q.2)
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "T" => continuousCochainsIntTower (diagram I M ht)
  (fun i ↦ continuous_action I M ht hM i.unop)
local notation "Q" => DerivedCategory.Q

/-- Derived limit of the complexes of continuous cochains modulo powers of an ideal. -/
abbrev derivedAdicCochains :=
  (ModuleTower.derivedLimit R).obj ((Q).obj (T).complexOfTowers)

variable [IsAdicComplete I M.V]

/-- Continuous cochains on the complete module represent the derived adic tower. -/
def derivedAdicCochainsIso :
    (Q).obj (continuousCochainsInt M hM) ≅ derivedAdicCochains I M ht hM := by
  have : ∀ i, DiscreteTopology ((diagram I M ht).obj i).V :=
    fun i ↦ discrete I M ht i.unop
  exact continuousCochainsIntDerivedLimitIso
    (fun i ↦ continuous_action I M ht hM i.unop) (AdicQuotient.isLimit I M ht)
    (fun n ↦ map_surjective I M ht (Nat.le_succ n))

@[reassoc]
theorem derivedAdicCochainsIso_hom_π (n : ℕ) :
    (derivedAdicCochainsIso I M ht hM).hom ≫ ModuleTower.derivedLimitπ (T).complexOfTowers n ≫
        (Q).map ((T).complexOfTowersEvalIso n).hom =
      (Q).map (continuousCochainsIntMap (ContinuousMonoidHom.id G) (proj I M n) hM
        (continuous_action I M ht hM n)) := by
  have : ∀ i, DiscreteTopology ((diagram I M ht).obj i).V :=
    fun i ↦ discrete I M ht i.unop
  exact continuousCochainsIntDerivedLimitIso_hom_π
    (fun i ↦ continuous_action I M ht hM i.unop) (AdicQuotient.isLimit I M ht)
    (fun k ↦ map_surjective I M ht (Nat.le_succ k)) n

variable {a : R} (ha : IsRegular a) (hreg : IsSMulRegular M.V a)

local notation "η" => DerivedCategory.principalDecalage ha

/-- Compute derived décalage on a regular model of completed continuous cochains. -/
def derivedAdicDecalageIso :
    (η).obj (derivedAdicCochains I M ht hM) ≅ (Q).obj (continuousDecalage hM hreg) :=
  (η).mapIso (derivedAdicCochainsIso I M ht hM).symm ≪≫
    DerivedCategory.principalDecalageQIso ha (regular_continuousCochains_extend hM hreg)

@[reassoc]
theorem derivedAdicDecalageIso_hom :
    (η).map (derivedAdicCochainsIso I M ht hM).hom ≫
        (derivedAdicDecalageIso I M ht hM ha hreg).hom =
      (DerivedCategory.principalDecalageQIso ha
        (regular_continuousCochains_extend hM hreg)).hom := by
  simp [derivedAdicDecalageIso]

end TopRep
