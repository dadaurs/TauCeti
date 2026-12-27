/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.DerivedLimit
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic

/-!
# Derived limit of a tower of cochain complexes

Regard the tower as one cochain complex in the category of module towers.
When each degree has vanishing first derived limit the limit complex computes
the derived limit. This identification respects the projection to each stage.
-/

public noncomputable section

namespace TauCeti.ComplexTower

open CategoryTheory Limits Opposite

universe u v w z

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι} (C : ComplexTower.{v} R c)

/-- Transpose a tower of complexes into a complex of towers. -/
@[expose] def complexOfTowers : HomologicalComplex (ModuleTower.{v} R) c where
  X := C.term
  d := C.dTower
  shape _ _ := C.dTower_eq_zero
  d_comp_d' i j k _ _ := C.dTower_comp_dTower i j k

/-- The evaluation of the transposed complex recovers the original complex at that stage. -/
@[expose, simps! hom_f inv_f]
def complexOfTowersEvalIso (n : ℕ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex c).obj
      C.complexOfTowers ≅ C.obj (op n) :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ Iso.refl _) fun i j _ ↦ by
    exact (Category.id_comp _).trans
      ((C.dTower_app i j (op n)).symm.trans (Category.comp_id _).symm)

variable (K : ComplexTower.{v} R (.up ℤ))

theorem limComplexFunctor_complexOfTowers :
    (ModuleTower.limComplexFunctor R).obj K.complexOfTowers = K.limComplex := (rfl)

/-- The comparison with the homotopy limit for towers with vanishing degreewise lim¹. -/
theorem quasiIso_homotopyLimitLift (h : ∀ i, Subsingleton (K.term i).limOne) :
    QuasiIso (ModuleTower.homotopyLimitLift K.complexOfTowers) :=
  ModuleTower.quasiIso_homotopyLimitLift h

variable [HasDerivedCategory.{w} (ModuleTower.{v} R)]
  [HasDerivedCategory.{z} (ModuleCat.{v} R)]

/-- The limit complex represents the derived limit in the degreewise lim¹-acyclic case. -/
def limComplexIsoDerivedLimit (h : ∀ i, Subsingleton (K.term i).limOne) :
    DerivedCategory.Q.obj K.limComplex ≅
      (ModuleTower.derivedLimit R).obj (DerivedCategory.Q.obj K.complexOfTowers) :=
  (ModuleTower.derivedLimitIsoLimComplex K.complexOfTowers h).symm

@[reassoc (attr := simp)]
theorem limComplexIsoDerivedLimit_hom_π (h : ∀ i, Subsingleton (K.term i).limOne) (n : ℕ) :
    (K.limComplexIsoDerivedLimit h).hom ≫ ModuleTower.derivedLimitπ K.complexOfTowers n ≫
      DerivedCategory.Q.map (K.complexOfTowersEvalIso n).hom =
      DerivedCategory.Q.map (K.limComplexπ n) := by
  refine (ModuleTower.derivedLimitIsoLimComplex_inv_comp_derivedLimitπ_assoc
    K.complexOfTowers h n (DerivedCategory.Q.map (K.complexOfTowersEvalIso n).hom)).trans ?_
  rw [← Functor.map_comp]
  apply congrArg DerivedCategory.Q.map
  ext i : 1
  erw [HomologicalComplex.comp_f, complexOfTowersEvalIso_hom_f, Category.comp_id,
    HomologicalComplex.comp_f, ModuleTower.limComplexι_app_f,
    NatTrans.mapHomologicalComplex_app_f, ModuleTower.limι_app, ModuleTower.productπ_app]
  apply ModuleCat.hom_ext
  refine Eq.trans ?_ (K.limComplexπ_f_hom n i).symm
  apply LinearMap.ext
  intro x
  exact ((K.term i).limπ_apply n x).symm

end TauCeti.ComplexTower
