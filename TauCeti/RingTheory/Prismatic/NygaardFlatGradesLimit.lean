/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.DerivedLimit

/-!
# Derived limits for discrete towers of modules

For a tower with vanishing first derived limit, the derived limit of the
tower in degree zero is the ordinary limit in degree zero. The identification
commutes with the projection maps. This applies to the finite reductions of
the transported divided Frobenius images and their cokernels.
-/

public noncomputable section

open CategoryTheory DerivedCategory Opposite

universe w w' v u

namespace TauCeti.ModuleTower

variable {R : Type u} [Ring R] (T : ModuleTower.{v} R) (hT : Subsingleton T.limOne)

local notation "K" =>
  Functor.obj (HomologicalComplex.single (ModuleTower R) (ComplexShape.up ℤ) 0) T

include hT in
private theorem subsingleton_limOne_single (i : ℤ) : Subsingleton ((K).X i).limOne := by
  by_cases hi : i = 0
  · subst i
    rw [HomologicalComplex.single_obj_X_self]
    exact hT
  · have hz := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 T i hi
    apply subsingleton_limOne_of_surjective
    intro n
    have : Subsingleton (((K).X i).obj (op n)) := ModuleCat.isZero_iff_subsingleton.mp
      (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).map_isZero hz)
    exact Function.surjective_to_subsingleton _

variable [HasDerivedCategory.{w} (ModuleTower.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

/-- A tower of modules with vanishing `lim¹` has discrete derived limit. -/
def derivedLimitSingleIso :
    (derivedLimit R).obj ((singleFunctor _ 0).obj T) ≅
      (singleFunctor _ 0).obj (ModuleCat.of R T.lim) :=
  derivedLimitIsoLimComplex K (subsingleton_limOne_single T hT) ≪≫
    Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (limFunctor R) (.up ℤ) 0).app T)

/-- Projection from the derived limit agrees with the usual coordinate projection. -/
theorem derivedLimitSingleIso_inv_π (n : ℕ) :
    (derivedLimitSingleIso T hT).inv ≫
      (derivedLimitπNatTrans R n).app ((singleFunctor _ 0).obj T) ≫
        (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapDerivedCategorySingleFunctor 0).hom.app
          T =
      (singleFunctor _ 0).map (ModuleCat.ofHom (T.limπ n)) := by
  change _ ≫ (derivedLimitπNatTrans R n).app (Q.obj K) ≫ _ = _
  rw [derivedLimitπNatTrans_app_Q_obj, Category.assoc,
    Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
  erw [derivedLimitSingleIso, Iso.trans_inv, Functor.mapIso_inv]
  erw [Category.assoc, derivedLimitIsoLimComplex_inv_comp_derivedLimitπ_assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  change Q.map _ = Q.map ((HomologicalComplex.single _ (.up ℤ) 0).map _)
  congr 1
  have hπ : (limComplexι R).app K ≫ (NatTrans.mapHomologicalComplex (productπ R n) _).app K =
      (NatTrans.mapHomologicalComplex (limι R ≫ productπ R n) _).app K := by
    ext i : 1
    rw [HomologicalComplex.comp_f, limComplexι_app_f]
    rfl
  rw [hπ, HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
  simp only [Functor.mapCochainComplexSingleFunctor, Category.assoc, Iso.inv_hom_id_app,
    Iso.app_inv]
  erw [Category.comp_id, Iso.inv_hom_id_app_assoc]
  rw [NatTrans.comp_app, limι_app]
  congr 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (T.limπ_apply n x).symm)

end TauCeti.ModuleTower
