/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.ComplexDerivedLimitMap

/-!
# Stage projections from the mapping cocone model for the homotopy limit

The projections are natural in the tower as actual chain maps.
On the ordinary inverse limit they recover the component projections.
-/

public noncomputable section

namespace TauCeti.ComplexTower

open CategoryTheory ModuleTower Opposite

universe u v

variable {R : Type u} [Ring R] (K : ComplexTower.{v} R (.up ℤ))

/-- The stage projection on the concrete homotopy limit. -/
def homotopyLimitπ (n : ℕ) :
    (homotopyLimitFunctor R).obj K.complexOfTowers ⟶ K.obj (op n) :=
  homotopyLimitFst K.complexOfTowers ≫
    (NatTrans.mapHomologicalComplex (productπ R n) _).app K.complexOfTowers ≫
    (K.complexOfTowersEvalIso n).hom

@[reassoc]
theorem homotopyLimitLift_π (n : ℕ) :
    homotopyLimitLift K.complexOfTowers ≫ K.homotopyLimitπ n = K.limComplexπ n := by
  rw [homotopyLimitπ, homotopyLimitLift_comp_homotopyLimitFst_assoc]
  ext i : 1
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, complexOfTowersEvalIso_hom_f,
    Category.comp_id, limComplexι_app_f, NatTrans.mapHomologicalComplex_app_f,
    limι_app, productπ_app]
  apply ModuleCat.hom_ext
  refine Eq.trans ?_ (K.limComplexπ_f_hom n i).symm
  apply LinearMap.ext
  intro x
  exact ((K.term i).limπ_apply n x).symm

universe w z

@[reassoc]
theorem derivedLimitFactors_hom_homotopyLimitπ [HasDerivedCategory.{w} (ModuleTower.{v} R)]
    [HasDerivedCategory.{z} (ModuleCat.{v} R)] (n : ℕ) :
    (derivedLimitFactors R).hom.app K.complexOfTowers ≫
        DerivedCategory.Q.map (K.homotopyLimitπ n) =
      derivedLimitπ K.complexOfTowers n ≫
        DerivedCategory.Q.map (K.complexOfTowersEvalIso n).hom := by
  rw [derivedLimitπ_def, Category.assoc, ← Functor.map_comp, Category.assoc, homotopyLimitπ]

variable {K} {L : ComplexTower.{v} R (.up ℤ)} (f : K ⟶ L)

@[reassoc]
theorem homotopyLimitπ_naturality (n : ℕ) :
    (homotopyLimitFunctor R).map (complexOfTowersMap f) ≫ L.homotopyLimitπ n =
      K.homotopyLimitπ n ≫ f.app (op n) := by
  simp only [homotopyLimitπ, homotopyLimitFunctor_map_comp_homotopyLimitFst_assoc,
    NatTrans.naturality_assoc, complexOfTowersEvalIso_naturality, Category.assoc]

end TauCeti.ComplexTower
