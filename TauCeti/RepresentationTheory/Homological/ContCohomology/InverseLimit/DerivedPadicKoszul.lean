/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerDerivedLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicKoszulInt

/-!
# The derived limit of p-adic cochain complexes in Koszul coordinates

The comparison with the Koszul complex of the limit factors through
continuous cochains of the limit. For surjective towers of discrete
p-primary modules the inverse of this comparison recovers the cochain
projections. No inverse limit of cohomology groups is taken.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep Opposite

universe w z

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  {F : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  {s : Cone F} (hs : IsLimit s)
  [∀ i, DiscreteTopology (F.obj i).V]
  (hF : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (F.obj i).V ↦
    (F.obj i).ρ q.1 q.2)
  (hp : ∀ i, IsAddPGroup p (F.obj i).V)

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])
local notation "hM" => continuous_ρ_of_isLimit hs hF
local notation "K" => koszulCochainComplex (differences p d s.pt) (commute p d s.pt)
local notation "T" => continuousCochainsIntTower F hF
local notation "φ" => continuousKoszulMapInt p d s.pt (hM)

/-- An explicit comparison on the ordinary inverse limit of cochain complexes. -/
def limComplexToKoszul : (T).limComplex ⟶ K :=
  (continuousCochainsIntTowerIso hF hs).inv ≫ φ

include hp in
theorem quasiIso_limComplexToKoszul : QuasiIso (limComplexToKoszul p d hs hF) := by
  have := quasiIso_continuousKoszulMapInt p d s.pt (hM)
    (quasiIso_continuousKoszulMap_of_isLimit p d hs hF hp)
  unfold limComplexToKoszul
  infer_instance

variable (hπ : ∀ n : ℕ, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op).hom)
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "Q" => DerivedCategory.Q

/-- The derived limit of the finite-stage cochains, computed by the action
differences on the limit module. -/
def derivedLimitToKoszul :
    (ModuleTower.derivedLimit R).obj ((Q).obj (T).complexOfTowers) ≅ (Q).obj (K) := by
  have := quasiIso_continuousKoszulMapInt p d s.pt (hM)
    (quasiIso_continuousKoszulMap_of_isLimit p d hs hF hp)
  have : IsIso ((Q).map φ) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr this
  exact (continuousCochainsIntDerivedLimitIso hF hs hπ).symm ≪≫ asIso ((Q).map φ)

@[reassoc]
theorem derivedLimitToKoszul_hom :
    (continuousCochainsIntDerivedLimitIso hF hs hπ).hom ≫
        (derivedLimitToKoszul p d hs hF hp hπ).hom = (Q).map φ := by
  simp [derivedLimitToKoszul]

@[reassoc]
theorem derivedLimitToKoszul_π (n : ℕ) :
    (Q).map φ ≫ (derivedLimitToKoszul p d hs hF hp hπ).inv ≫
      ModuleTower.derivedLimitπ (T).complexOfTowers n ≫
      (Q).map ((T).complexOfTowersEvalIso n).hom =
    (Q).map (continuousCochainsIntMap (ContinuousMonoidHom.id Γ)
      (s.π.app (op n)) (hM) (hF (op n))) := by
  rw [← derivedLimitToKoszul_hom p d hs hF hp hπ, Category.assoc,
    Iso.hom_inv_id_assoc, continuousCochainsIntDerivedLimitIso_hom_π]

end TauCeti.IntegerLattice
