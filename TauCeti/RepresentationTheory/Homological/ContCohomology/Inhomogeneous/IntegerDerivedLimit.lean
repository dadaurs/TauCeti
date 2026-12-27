/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerTower
public import TauCeti.Algebra.Category.ModuleCat.Tower.ComplexDerivedLimit

/-!
# Derived limits of continuous cochains

For a tower of discrete continuous representations with surjective
transitions, the continuous cochains of the limit compute the derived
limit of the integer-indexed complexes. The comparison is induced by the
coefficient projections and recovers them after projection to each stage.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits Opposite TauCeti

universe u v w z t

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {F : ℕᵒᵖ ⥤ TopRep.{max v w} k G}
  (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2)
  {c : Cone F} (hc : IsLimit c)
  [∀ j, DiscreteTopology (F.obj j).V]
  (hs : ∀ n : ℕ, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op).hom)

local notation "T" => continuousCochainsIntTower F hF
local notation "hcρ" => continuous_ρ_of_isLimit (F := F) hc hF

/-- The explicit comparison from cochains of the limit to the homotopy limit. -/
@[expose] def continuousCochainsIntToHomotopyLimit :
    continuousCochainsInt c.pt hcρ ⟶ (ModuleTower.homotopyLimitFunctor k).obj
      (T).complexOfTowers :=
  (continuousCochainsIntTowerIso hF hc).hom ≫ ModuleTower.homotopyLimitLift (T).complexOfTowers

include hs in
theorem quasiIso_continuousCochainsIntToHomotopyLimit :
    QuasiIso (continuousCochainsIntToHomotopyLimit hF hc) := by
  exact (quasiIso_iff_comp_left (continuousCochainsIntTowerIso hF hc).hom
    (ModuleTower.homotopyLimitLift (T).complexOfTowers)).mpr
      ((T).quasiIso_homotopyLimitLift (continuousCochainsIntTower_subsingleton_limOne hF hs))

variable [HasDerivedCategory.{z} (ModuleTower.{max v w} k)]
  [HasDerivedCategory.{t} (ModuleCat.{max v w} k)]

/-- Continuous cochains of the coefficient limit compute the derived limit of cochains. -/
def continuousCochainsIntDerivedLimitIso :
    DerivedCategory.Q.obj (continuousCochainsInt c.pt hcρ) ≅
      (ModuleTower.derivedLimit k).obj (DerivedCategory.Q.obj (T).complexOfTowers) :=
  DerivedCategory.Q.mapIso (continuousCochainsIntTowerIso hF hc) ≪≫
    (T).limComplexIsoDerivedLimit (continuousCochainsIntTower_subsingleton_limOne hF hs)

@[reassoc (attr := simp)]
theorem continuousCochainsIntDerivedLimitIso_hom_π (n : ℕ) :
    (continuousCochainsIntDerivedLimitIso hF hc hs).hom ≫
        ModuleTower.derivedLimitπ (T).complexOfTowers n ≫
        DerivedCategory.Q.map ((T).complexOfTowersEvalIso n).hom =
      DerivedCategory.Q.map
        (continuousCochainsIntMap (ContinuousMonoidHom.id G) (c.π.app (op n)) hcρ (hF (op n))) := by
  rw [continuousCochainsIntDerivedLimitIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    ComplexTower.limComplexIsoDerivedLimit_hom_π, ← Functor.map_comp,
    continuousCochainsIntTowerIso_hom_π]
  rfl

end TopRep
