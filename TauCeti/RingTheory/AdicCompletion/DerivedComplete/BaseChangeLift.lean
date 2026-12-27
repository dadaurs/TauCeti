/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.RightTExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Lifting morphisms to derived completed base change

For a ring map `f : A → B`, and a finitely generated ideal `I` in the target,
maps from the derived completed base change to an `I`-complete object are
adjoint to maps to the restriction of scalars. We give the explicit lift on
modules, its naturality and its value on the structure map.
-/

public noncomputable section

open CategoryTheory DerivedCategory

universe w w' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) {I : Ideal B} (hI : I.FG)

local notation "R" => ModuleCat.restrictScalars f
local notation "T" => derivedCompletedBaseChange I hI f

/-- Completed adjunction with a complete target. -/
def derivedCompletedHomEquiv (X : DerivedCategory (ModuleCat.{u} A))
    {Y : DerivedCategory (ModuleCat.{u} B)} (hY : derivedComplete I Y) :
    ((T).obj X ⟶ Y) ≃ (X ⟶ (R).mapDerivedCategory.obj Y) :=
  (Equiv.ofBijective _ (hY.bijective_derivedCompletionUnit_app_comp hI
    ((derivedExtendScalars f).obj X))).trans ((derivedExtendScalarsAdj f).homEquiv X Y)

theorem derivedCompletedHomEquiv_apply (X : DerivedCategory (ModuleCat.{u} A))
    {Y : DerivedCategory (ModuleCat.{u} B)} (hY : derivedComplete I Y) (g : (T).obj X ⟶ Y) :
    derivedCompletedHomEquiv f hI X hY g =
      (derivedExtendScalarsAdj f).homEquiv X Y ((derivedCompletionUnit I hI).app _ ≫ g) :=
  by rfl

variable {X X' : ModuleCat.{u} A} {Y Y' : ModuleCat.{u} B}
  (hY : IsDerivedComplete I Y) (g : X ⟶ (ModuleCat.restrictScalars f).obj Y)

/-- The derived extension of a module map into a complete module. -/
def derivedCompletedLift :
    (T).obj ((singleFunctor _ 0).obj X) ⟶ (singleFunctor _ 0).obj Y :=
  (derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hY)).symm
    ((singleFunctor _ 0).map g ≫ ((R).mapDerivedCategorySingleFunctor 0).inv.app Y)

theorem derivedCompletedHomEquiv_lift :
    derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hY)
      (derivedCompletedLift f hI hY g) =
        (singleFunctor _ 0).map g ≫ ((R).mapDerivedCategorySingleFunctor 0).inv.app Y :=
  Equiv.apply_symm_apply _ _

/-- The lift commutes with precomposition over the source ring. -/
theorem derivedCompletedLift_pre (k : X' ⟶ X) :
    (T).map ((singleFunctor _ 0).map k) ≫ derivedCompletedLift f hI hY g =
      derivedCompletedLift f hI hY (k ≫ g) := by
  apply (derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hY)).injective
  rw [derivedCompletedHomEquiv_lift, derivedCompletedHomEquiv_apply, Functor.comp_map,
    ← Category.assoc, ← NatTrans.naturality, Category.assoc]
  change (derivedExtendScalarsAdj f).homEquiv _ _
    ((derivedExtendScalars f).map _ ≫ _) = _
  rw [Adjunction.homEquiv_naturality_left,
    ← derivedCompletedHomEquiv_apply _ hI _ (derivedComplete_singleFunctor_iff.mpr hY)
    (derivedCompletedLift f hI hY g), derivedCompletedHomEquiv_lift, Functor.map_comp,
    Category.assoc]

/-- The lift commutes with postcomposition between complete targets. -/
theorem derivedCompletedLift_post (hY' : IsDerivedComplete I Y') (k : Y ⟶ Y') :
    derivedCompletedLift f hI hY g ≫ (singleFunctor _ 0).map k =
      derivedCompletedLift f hI hY' (g ≫ (R).map k) := by
  apply (derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hY')).injective
  rw [derivedCompletedHomEquiv_lift, derivedCompletedHomEquiv_apply, ← Category.assoc,
    Adjunction.homEquiv_naturality_right,
    ← derivedCompletedHomEquiv_apply _ hI _ (derivedComplete_singleFunctor_iff.mpr hY)
      (derivedCompletedLift f hI hY g), derivedCompletedHomEquiv_lift, Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (((R).mapDerivedCategorySingleFunctor 0).inv.naturality k).symm

/-- The lift of the structure map is the derived unit identification. -/
theorem derivedCompletedLift_unit (hB : IsDerivedComplete I B) :
    derivedCompletedLift f hI (Y := ModuleCat.of B B) hB (Functor.LaxMonoidal.ε (R)) =
      (derivedCompletedBaseChangeUnitIso I hI f hB).hom := by
  apply (derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hB)).injective
  have := (isIso_derivedCompletionUnit_app_iff I hI
    ((singleFunctor _ 0).obj (ModuleCat.of B B))).2 (derivedComplete_singleFunctor_iff.mpr hB)
  rw [derivedCompletedHomEquiv_lift, derivedCompletedHomEquiv_apply,
    derivedCompletedBaseChangeUnitIso_hom,
    ← Category.assoc, ← NatTrans.naturality, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id, Adjunction.homEquiv_unit]
  exact (f.derivedExtendScalarsAdj_unit_app_comp_derivedExtendScalarsUnitIso 0).symm

end TauCeti
