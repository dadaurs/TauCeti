/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Functor
public import TauCeti.Algebra.Category.ModuleCat.Tower.ComplexDerivedLimit

/-!
# Derived limits of maps of towers of complexes

A stagewise quasi-isomorphism induces an isomorphism of derived limits
compatible with the projections. No condition on the transition maps is needed.
-/

public noncomputable section

namespace TauCeti.ComplexTower

open CategoryTheory Limits Opposite

universe u v w z

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S T : ComplexTower.{v} R c} (f : S ⟶ T)

/-- Transpose a map of towers to a map of complexes in the category of towers. -/
@[expose] def complexOfTowersMap : S.complexOfTowers ⟶ T.complexOfTowers where
  f i := Functor.whiskerRight f (HomologicalComplex.eval _ c i)
  comm' i j _ := by
    ext n : 2
    erw [NatTrans.comp_app, NatTrans.comp_app, dTower_app, dTower_app]
    exact (f.app n).comm i j

@[reassoc]
theorem complexOfTowersEvalIso_naturality (n : ℕ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex c).map
        (complexOfTowersMap f) ≫ (T.complexOfTowersEvalIso n).hom =
      (S.complexOfTowersEvalIso n).hom ≫ f.app (op n) := by
  ext i : 1
  rfl

theorem quasiIso_complexOfTowersMap_iff :
    QuasiIso (complexOfTowersMap f) ↔ ∀ n : ℕ, QuasiIso (f.app (op n)) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  have e (n : ℕ) :
      QuasiIso ((((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex c).map
        (complexOfTowersMap f)) ↔ QuasiIso (f.app (op n)) := by
    rw [← quasiIso_iff_comp_right _ (T.complexOfTowersEvalIso n).hom,
      complexOfTowersEvalIso_naturality, quasiIso_iff_comp_left]
  exact ⟨fun h n ↦ (e n).mp (h _), fun h n ↦ (e n.unop).mpr (h _)⟩

variable {K L : ComplexTower.{v} R (.up ℤ)} (g : K ⟶ L)
  [HasDerivedCategory.{w} (ModuleTower.{v} R)] [HasDerivedCategory.{z} (ModuleCat.{v} R)]
  (hg : ∀ n : ℕ, QuasiIso (g.app (op n)))

local notation "Q" => DerivedCategory.Q

/-- Transport the derived limit along a stagewise quasi-isomorphism. -/
def derivedLimitIsoOfQuasiIso :
    (ModuleTower.derivedLimit R).obj ((Q).obj K.complexOfTowers) ≅
      (ModuleTower.derivedLimit R).obj ((Q).obj L.complexOfTowers) := by
  have : IsIso ((Q).map (complexOfTowersMap g)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_complexOfTowersMap_iff g).mpr hg)
  exact (ModuleTower.derivedLimit R).mapIso (asIso ((Q).map (complexOfTowersMap g)))

open ModuleTower

@[reassoc]
theorem derivedLimitIsoOfQuasiIso_hom_π (n : ℕ) :
    (derivedLimitIsoOfQuasiIso g hg).hom ≫ derivedLimitπ L.complexOfTowers n ≫
        (Q).map (L.complexOfTowersEvalIso n).hom =
      derivedLimitπ K.complexOfTowers n ≫ (Q).map (K.complexOfTowersEvalIso n).hom ≫
        (Q).map (g.app (op n)) := by
  have e := (derivedLimitFactors R).hom.naturality (complexOfTowersMap g)
  simp only [Functor.comp_map] at e
  unfold derivedLimitIsoOfQuasiIso
  rw [Functor.mapIso_hom, asIso_hom, derivedLimitπ_def, derivedLimitπ_def, Category.assoc,
    ← Category.assoc, e, Category.assoc]
  simp only [Category.assoc, ← Functor.map_comp,
    homotopyLimitFunctor_map_comp_homotopyLimitFst_assoc,
    NatTrans.naturality_assoc, complexOfTowersEvalIso_naturality]

end TauCeti.ComplexTower
