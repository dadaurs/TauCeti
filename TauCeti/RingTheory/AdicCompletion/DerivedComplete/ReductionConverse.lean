/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionLift
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareReduction
public import TauCeti.RingTheory.Prismatic.NygaardStepReduction

/-!
# Complete extensions from ordinary reduction and two Tor bounds

The converse to reduction of a complete extension is valid when the
derived special fibres of the source and target are discrete. In fact
the entire derived completed lift is then invertible.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

universe w w' v u

namespace TauCeti

open Prismatic.Nygaard

private theorem isIso_of_discrete_reduction {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    {X Y : DerivedCategory (ModuleCat.{u} A)} (f : X ⟶ Y)
    (hx : X.IsGE 0) (hy : Y.IsGE 0) (lx : X.IsLE 0) (ly : Y.IsLE 0)
    (h : IsIso ((homologyFunctor (ModuleCat A) 0).map f)) : IsIso f := by
  refine (DerivedCategory.isIso_iff _ _).mpr fun n ↦ ?_
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · exact (isZero_of_isGE X 0 n hn).isIso (isZero_of_isGE Y 0 n hn) _
  · exact h
  · exact (isZero_of_isLE X 0 n hn).isIso (isZero_of_isLE Y 0 n hn) _

variable {R A : Type u} [CommRing R] [CommRing A] {i : R →+* A}
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  {I : Ideal A} (hI : I.FG) [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]
  {X : ModuleCat.{u} R} {Y : ModuleCat.{u} A} (hY : IsDerivedComplete I Y)
  (g : X ⟶ (ModuleCat.restrictScalars i).obj Y)

local notation "q" => Ideal.Quotient.mk I
local notation "E" => ModuleCat.extendScalars q
local notation "F" => ModuleCat.extendRestrictScalarsAdj i

theorem isIso_derivedCompletedLift_iff_reduction
    (hx : ((derivedExtendScalars (Ideal.Quotient.mk I)).obj
      ((transport (derivedExtendScalars i)).obj X)).IsGE 0)
    (hy : ((derivedExtendScalars (Ideal.Quotient.mk I)).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj Y)).IsGE 0) :
    IsIso (derivedCompletedLift i hI hY g) ↔
      IsIso ((E).map (((F).homEquiv X Y).symm g)) := by
  rw [isIso_derivedCompletedLift_iff, ← isIso_homology_reduction_scalarLift_iff]
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  have : ((transport (derivedExtendScalars i)).obj X).IsLE 0 :=
    isLE_derivedExtendScalars i ((singleFunctor _ 0).obj X) 0 inferInstance
  exact isIso_of_discrete_reduction _ hx hy (isLE_derivedExtendScalars q _ 0 inferInstance)
    (isLE_derivedExtendScalars q _ 0 inferInstance) h

include hI hY in
/-- Detect the universal property on the ordinary closed fibre. -/
theorem isCompleteExtension_iff_reduction
    (hx : ((derivedExtendScalars (Ideal.Quotient.mk I)).obj
      ((transport (derivedExtendScalars i)).obj X)).IsGE 0)
    (hy : ((derivedExtendScalars (Ideal.Quotient.mk I)).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj Y)).IsGE 0) :
    IsCompleteExtension i I g ↔ IsIso ((E).map (((F).homEquiv X Y).symm g)) := by
  refine ⟨fun h ↦ h.isIso_reduction (by rw [Ideal.mk_ker]), fun h ↦ ?_⟩
  have := (isIso_derivedCompletedLift_iff_reduction hI hY g hx hy).mpr h
  exact (isIso_homology_derivedCompletedLift_iff i hI hY g).mp inferInstance

end TauCeti
