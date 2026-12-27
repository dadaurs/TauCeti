/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.ComplexHomotopyLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerMittagLeffler
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.DerivedPadicTower

/-!
# Alternating evaluation into the homotopy limit

For a tower of finite discrete p-primary modules, continuous cochains of
the limit map quasi-isomorphically to the homotopy limit of the Koszul
complexes. More generally it suffices that the coefficient images stabilize.
The stage formulas hold on cochains, even without stabilization.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits Opposite TopRep ComplexTower ModuleTower

universe w z

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  {F : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  (hF : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (F.obj i).V ↦
    (F.obj i).ρ q.1 q.2)
  {s : Cone F} (hs : IsLimit s)

local notation "U" => padicKoszulTower p d F
local notation "hM" => continuous_ρ_of_isLimit hs hF
local notation "φ" => continuousKoszulMapInt p d s.pt (hM)
local notation "C" => continuousCochainsInt s.pt (hM)

/-- Map to the mapping cocone by alternating evaluation in the coefficient tower. -/
def toKoszulHomotopyLimit : (C) ⟶ (homotopyLimitFunctor R).obj (U).complexOfTowers :=
  continuousCochainsIntToHomotopyLimit hF hs ≫
    (homotopyLimitFunctor R).map (complexOfTowersMap (padicKoszulComparison p d F hF))

@[reassoc]
theorem toKoszulHomotopyLimit_π (n : ℕ) :
    toKoszulHomotopyLimit p d hF hs ≫ (U).homotopyLimitπ n =
      φ ≫ padicKoszulIntMap p d (s.π.app (op n)) := by
  unfold toKoszulHomotopyLimit continuousCochainsIntToHomotopyLimit
  erw [Category.assoc, homotopyLimitπ_naturality, Category.assoc, homotopyLimitLift_π_assoc,
    continuousCochainsIntTowerIso_hom_π_assoc]
  exact continuousKoszulMapInt_naturality p d (hM) (hF (op n)) (s.π.app (op n))

theorem toKoszulHomotopyLimit_apply (n i : ℕ) (x : (C).X (i : ℤ)) (J : Finset (Fin d)) :
    (((toKoszulHomotopyLimit p d hF hs ≫ (U).homotopyLimitπ n).f (i : ℤ)) x).val J =
      (s.π.app (op n)).hom (alternatingEval (padicDirection p d) i
        ((continuousCochainsIntXIso s.pt (hM) i).hom x) J) := by
  erw [toKoszulHomotopyLimit_π, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    padicKoszulIntMap_apply, Function.comp_apply, continuousKoszulMapInt_apply]
  rfl

variable [∀ i, DiscreteTopology (F.obj i).V]
  (hp : ∀ i, IsAddPGroup p (F.obj i).V)
  (hm : (F ⋙ forget (TopRep R (Multiplicative (Fin d → ℤ_[p])))).IsMittagLeffler)

include hp hm in
theorem quasiIso_toKoszulHomotopyLimit :
    QuasiIso (toKoszulHomotopyLimit p d hF hs) := by
  have := quasiIso_continuousCochainsIntToHomotopyLimit_of_isMittagLeffler hF hm hs
  have := (quasiIso_complexOfTowersMap_iff (padicKoszulComparison p d F hF)).mpr
    (fun n ↦ quasiIso_padicKoszulComparison_app p d F hF (op n) (hp _))
  unfold toKoszulHomotopyLimit
  infer_instance

include hp in
theorem quasiIso_toKoszulHomotopyLimit_of_finite [∀ i, Finite (F.obj i).V] :
    QuasiIso (toKoszulHomotopyLimit p d hF hs) :=
  quasiIso_toKoszulHomotopyLimit p d hF hs hp (isMittagLeffler_forget_of_finite F)

variable [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "Q" => DerivedCategory.Q

/-- Compute the derived limit of the Koszul tower under stabilization of images. -/
def padicKoszulIsoDerivedLimitOfML :
    (Q).obj (padicKoszulInt p d s.pt) ≅ (derivedLimit R).obj ((Q).obj (U).complexOfTowers) := by
  have : IsIso ((Q).map φ) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (quasiIso_continuousKoszulMapInt p d s.pt (hM)
      (quasiIso_continuousKoszulMap_of_isLimit p d hs hF hp))
  have : IsIso ((Q).map (toKoszulHomotopyLimit p d hF hs)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (quasiIso_toKoszulHomotopyLimit p d hF hs hp hm)
  exact (asIso ((Q).map φ)).symm ≪≫ asIso ((Q).map (toKoszulHomotopyLimit p d hF hs)) ≪≫
    ((derivedLimitFactors R).app (U).complexOfTowers).symm

@[reassoc]
theorem padicKoszulIsoDerivedLimitOfML_hom_π (n : ℕ) :
    (padicKoszulIsoDerivedLimitOfML p d hF hs hp hm).hom ≫
        derivedLimitπ (U).complexOfTowers n ≫ (Q).map ((U).complexOfTowersEvalIso n).hom =
      (Q).map (padicKoszulIntMap p d (s.π.app (op n))) := by
  rw [← derivedLimitFactors_hom_homotopyLimitπ, padicKoszulIsoDerivedLimitOfML,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, asIso_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp,
    toKoszulHomotopyLimit_π]
  erw [Functor.map_comp, asIso_inv, IsIso.inv_hom_id_assoc]
  rfl

end TauCeti.IntegerLattice
