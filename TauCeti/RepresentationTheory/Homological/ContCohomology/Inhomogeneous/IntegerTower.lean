/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerLimit
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic

/-!
# Towers of integer-indexed continuous cochains

A tower of discrete continuous representations with surjective transition
maps gives a tower of cochain complexes with surjective transitions in
every degree. The tower's limit complex consists of the continuous cochains
of the limit representation.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits Opposite TauCeti

universe u v w

attribute [local instance] ModuleCat.hasLimitsOfShape

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {F : ℕᵒᵖ ⥤ TopRep.{max v w} k G}
  (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2)
  {c : Cone F} (hc : IsLimit c)

variable (F) in
/-- Integer-indexed cochains of a tower of coefficients, as a tower of complexes. -/
abbrev continuousCochainsIntTower : ComplexTower.{max v w} k (.up ℤ) :=
  continuousCochainsIntDiagram F hF

local notation "T" => continuousCochainsIntTower F hF
local notation "hcρ" => continuous_ρ_of_isLimit (F := F) hc hF

/-- Comparison with the concrete limit complex in the Milnor sequence. -/
def continuousCochainsIntTowerIso :
    continuousCochainsInt c.pt hcρ ≅ (T).limComplex :=
  IsLimit.conePointUniqueUpToIso (isLimitContinuousCochainsInt (F := F) hF hc)
    (T).isLimitLimComplexCone

@[reassoc (attr := simp)]
theorem continuousCochainsIntTowerIso_hom_π (n : ℕ) :
    (continuousCochainsIntTowerIso hF hc).hom ≫ (T).limComplexπ n =
      continuousCochainsIntMap (ContinuousMonoidHom.id G) (c.π.app (op n)) hcρ (hF (op n)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitContinuousCochainsInt (F := F) hF hc)
    (T).isLimitLimComplexCone (op n)

variable [∀ j, DiscreteTopology (F.obj j).V]
  (hs : ∀ n : ℕ, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op).hom)

include hs in
theorem continuousCochainsIntTower_surjective (i : ℤ) (n : ℕ) :
    Function.Surjective (((T).term i).transition n) := by
  rw [ModuleTower.transition_def]
  exact continuousCochainsIntMap_f_surjective_of_discrete (hF (op (n + 1)))
    (F.map (homOfLE (Nat.le_succ n)).op) (hs n) (hF (op n)) i

include hs in
theorem continuousCochainsIntTower_subsingleton_limOne (i : ℤ) :
    Subsingleton ((T).term i).limOne :=
  ModuleTower.subsingleton_limOne_of_surjective _ (continuousCochainsIntTower_surjective hF hs i)

end TopRep
