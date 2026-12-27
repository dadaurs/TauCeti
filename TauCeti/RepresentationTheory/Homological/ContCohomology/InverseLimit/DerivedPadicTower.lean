/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.ComplexDerivedLimitMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.DerivedPadicKoszul
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicKoszulFunctor

/-!
# Derived limits of p-adic Koszul towers

Alternating evaluation identifies the derived towers for arbitrary
transitions. For surjective transitions the Koszul complex of the limit
computes the derived limit, compatibly with the coordinate projections.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits Opposite TopRep ComplexTower

universe w z

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  (F : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p])))

/-- The tower of Koszul complexes for the coordinate differences. -/
abbrev padicKoszulTower : ComplexTower.{0} R (.up ℤ) := F ⋙ padicKoszulFunctor p d R

variable [∀ i, DiscreteTopology (F.obj i).V]
  (hF : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (F.obj i).V ↦
    (F.obj i).ρ q.1 q.2)
  (hp : ∀ i, IsAddPGroup p (F.obj i).V)
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "Q" => DerivedCategory.Q
local notation "T" => continuousCochainsIntTower F hF
local notation "U" => padicKoszulTower p d F
local notation "L" => ModuleTower.derivedLimit R

/-- Comparison over the entire tower without hypotheses on transitions. -/
def derivedPadicComparison :
    (L).obj ((Q).obj (T).complexOfTowers) ≅ (L).obj ((Q).obj (U).complexOfTowers) :=
  derivedLimitIsoOfQuasiIso (padicKoszulComparison p d F hF)
    (fun n ↦ quasiIso_padicKoszulComparison_app p d F hF (op n) (hp _))

@[reassoc]
theorem derivedPadicComparison_hom_π (n : ℕ) :
    (derivedPadicComparison p d F hF hp).hom ≫ ModuleTower.derivedLimitπ (U).complexOfTowers n ≫
        (Q).map ((U).complexOfTowersEvalIso n).hom =
      ModuleTower.derivedLimitπ (T).complexOfTowers n ≫
        (Q).map ((T).complexOfTowersEvalIso n).hom ≫
        (Q).map (continuousKoszulMapInt p d (F.obj (op n)) (hF (op n))) :=
  derivedLimitIsoOfQuasiIso_hom_π (padicKoszulComparison p d F hF)
    (fun k ↦ quasiIso_padicKoszulComparison_app p d F hF (op k) (hp _)) n

variable {F} {s : Cone F} (hs : IsLimit s)
  (hπ : ∀ n : ℕ, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op).hom)

/-- The coordinate complex of the limit represents the derived Koszul tower. -/
def padicKoszulIsoDerivedLimit :
    (Q).obj (padicKoszulInt p d s.pt) ≅ (L).obj ((Q).obj (U).complexOfTowers) :=
  (derivedLimitToKoszul p d hs hF hp hπ).symm ≪≫ derivedPadicComparison p d F hF hp

@[reassoc]
theorem padicKoszulIsoDerivedLimit_hom_π (n : ℕ) :
    (padicKoszulIsoDerivedLimit p d hF hp hs hπ).hom ≫
        ModuleTower.derivedLimitπ (U).complexOfTowers n ≫
        (Q).map ((U).complexOfTowersEvalIso n).hom =
      (Q).map (padicKoszulIntMap p d (s.π.app (op n))) := by
  have hM := continuous_ρ_of_isLimit hs hF
  have : IsIso ((Q).map (continuousKoszulMapInt p d s.pt hM)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (quasiIso_continuousKoszulMapInt p d s.pt hM
        (quasiIso_continuousKoszulMap_of_isLimit p d hs hF hp))
  apply (cancel_epi ((Q).map (continuousKoszulMapInt p d s.pt hM))).mp
  rw [padicKoszulIsoDerivedLimit, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    derivedPadicComparison_hom_π]
  erw [derivedLimitToKoszul_π_assoc p d hs hF hp hπ n, ← Functor.map_comp,
    ← Functor.map_comp, continuousKoszulMapInt_naturality]

end TauCeti.IntegerLattice
