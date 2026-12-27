/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeLift
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.RightTExact

/-!
# Universal property of H⁰ of completed extension of scalars

For a map of modules into a derived complete target, invertibility of
the comparison on H⁰ can be checked by mapping into derived complete
modules. Higher Tor groups need not vanish and the test modules need
not be classically separated.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

universe w w' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) {I : Ideal B} (hI : I.FG)
  {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B} (hY : IsDerivedComplete I Y)

local notation "R" => ModuleCat.restrictScalars f
local notation "T" => derivedCompletedBaseChange I hI f
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "H" => homologyFunctor (ModuleCat B) 0
local notation "U" => Functor.obj T (Functor.obj (singleFunctor _ 0) X)

/-- Maps into complete modules extend uniquely to the completed derived tensor. -/
theorem bijective_derivedCompletedLift :
    Function.Bijective (derivedCompletedLift f hI (X := X) hY) := by
  let e := derivedCompletedHomEquiv f hI ((singleFunctor _ 0).obj X)
    ((derivedComplete_singleFunctor_iff (m := 0) (N := Y)).mpr hY)
  constructor
  · intro g k h
    apply (singleFunctor _ 0).map_injective
    apply (cancel_mono (((R).mapDerivedCategorySingleFunctor 0).inv.app Y)).mp
    rw [← derivedCompletedHomEquiv_lift f hI hY, h, derivedCompletedHomEquiv_lift]
  · intro g
    let i := ((R).mapDerivedCategorySingleFunctor 0).app Y
    obtain ⟨k, hk⟩ := (singleFunctor _ 0).map_surjective (e g ≫ i.hom)
    refine ⟨k, e.injective ?_⟩
    change derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hY)
      (derivedCompletedLift f hI hY k) = e g
    rw [derivedCompletedHomEquiv_lift, hk]
    refine (Category.assoc (e g) i.hom i.inv).trans ?_
    rw [i.hom_inv_id]
    exact Category.comp_id _

/-- The ordinary universal property satisfied by an extension into
derived complete modules. -/
@[expose] def IsCompleteExtension (I : Ideal B) (g : X ⟶ (R).obj Y) : Prop :=
  ∀ (Z : ModuleCat.{u} B), IsDerivedComplete I Z →
    Function.Bijective (fun k : Y ⟶ Z ↦ g ≫ (R).map k)

variable (g : X ⟶ (ModuleCat.restrictScalars f).obj Y)

/-- The universal property is equivalent to invertibility on H⁰. -/
theorem isIso_homology_derivedCompletedLift_iff :
    IsIso ((H).map (derivedCompletedLift f hI hY g)) ↔ IsCompleteExtension f I g := by
  have hu : (U).IsLE 0 := (T).isLE_obj t t _ 0
  let l := derivedCompletedLift f hI hY g
  let u := homAddEquivOfIsLE (Y := U) (q := 0) Y l
  have aux (Z : ModuleCat.{u} B) (hZ : IsDerivedComplete I Z) :
      Function.Bijective (fun k : Y ⟶ Z ↦ u ≫ k) ↔
        Function.Bijective (fun k : Y ⟶ Z ↦ g ≫ (R).map k) := by
    have h : (fun k : Y ⟶ Z ↦ u ≫ k) =
        (homAddEquivOfIsLE (Y := U) (q := 0) Z) ∘
          derivedCompletedLift f hI hZ ∘ (fun k : Y ⟶ Z ↦ g ≫ (R).map k) := by
      funext k
      dsimp only [Function.comp_apply, u, l]
      rw [← derivedCompletedLift_post, homAddEquivOfIsLE_comp]
    rw [h, (homAddEquivOfIsLE (Y := U) (q := 0) Z).bijective.of_comp_iff',
      (bijective_derivedCompletedLift f hI (X := X) hZ).of_comp_iff']
  have he : IsIso u ↔ IsIso ((H).map l) := by
    unfold u
    rw [homAddEquivOfIsLE_apply, isIso_comp_right_iff]
  rw [← he]
  constructor
  · intro h Z hZ
    exact (aux Z hZ).mp (Iso.homCongr (asIso u).symm (Iso.refl Z)).bijective
  · intro h
    have hX : IsDerivedComplete I ((H).obj U) :=
      derivedComplete_iff_isDerivedComplete_homology.mp
        (derivedComplete_derivedCompletion_obj _ _ _) 0
    obtain ⟨v, hv⟩ := ((aux _ hX).mpr (h _ hX)).surjective (𝟙 _)
    change u ≫ v = 𝟙 _ at hv
    refine ⟨v, hv, ((aux Y hY).mpr (h Y hY)).injective ?_⟩
    rw [← Category.assoc, hv, Category.id_comp, Category.comp_id]

/-- Once negative cohomology vanishes the same property detects
invertibility of the derived comparison. -/
theorem isIso_derivedCompletedLift_of_isGE (hu : (U).IsGE 0)
    (he : IsCompleteExtension f I g) : IsIso (derivedCompletedLift f hI hY g) := by
  have : (U).IsLE 0 := (T).isLE_obj t t _ 0
  have := (isIso_homology_derivedCompletedLift_iff f hI hY g).mpr he
  let l := derivedCompletedLift f hI hY g
  have h : l = (isoSingleFunctorHomology U 0).hom ≫
      (S).map ((H).map l ≫ (singleFunctorCompHomologyFunctorIso _ 0).hom.app Y) := by
    apply (homAddEquivOfIsLE _).injective
    rw [homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply]
    exact (homologyFunctor_map_isoSingleFunctorHomology_hom_comp (Y := U) (q := 0) (B := Y)
      ((H).map l ≫ (singleFunctorCompHomologyFunctorIso _ 0).hom.app Y)).symm
  change IsIso l
  rw [h]
  infer_instance

end TauCeti
