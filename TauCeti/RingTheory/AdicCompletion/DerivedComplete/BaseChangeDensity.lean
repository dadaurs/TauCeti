/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeH0

/-!
# Surjectivity of completed base change from density modulo a parameter

The image on H⁰ of the derived completed tensor contains the span
of the original image. Generation modulo a parameter therefore implies
surjectivity by derived Nakayama.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

open scoped Pointwise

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

variable (g : X ⟶ (ModuleCat.restrictScalars f).obj Y)

/-- Degree-zero map of a completed lift, with the target identified
with the original module. -/
@[expose] def completedLiftH0 : (H).obj U ⟶ Y :=
  (H).map (derivedCompletedLift f hI hY g) ≫
    (singleFunctorCompHomologyFunctorIso _ 0).hom.app Y

theorem completedLiftH0_post {Z : ModuleCat.{u} B} (hZ : IsDerivedComplete I Z)
    (k : Y ⟶ Z) :
    completedLiftH0 f hI hY g ≫ k = completedLiftH0 f hI hZ (g ≫ (R).map k) := by
  have : (U).IsLE 0 := (T).isLE_obj t t _ 0
  unfold completedLiftH0
  rw [← derivedCompletedLift_post, ← homAddEquivOfIsLE_apply, ← homAddEquivOfIsLE_apply,
    homAddEquivOfIsLE_comp]

/-- The image of the original map lands in the image after extension. -/
theorem span_le_range_completedLiftH0 :
    Submodule.span B (Set.range (fun x ↦ (show Y from g x))) ≤
      (completedLiftH0 f hI hY g).hom.range := by
  have : (U).IsLE 0 := (T).isLE_obj t t _ 0
  have hx : IsDerivedComplete I ((H).obj U) :=
    derivedComplete_iff_isDerivedComplete_homology.mp
      (derivedComplete_derivedCompletion_obj _ _ _) 0
  let a := homAddEquivOfIsLE (Y := U) (q := 0) ((H).obj U)
  obtain ⟨k, hk⟩ := (bijective_derivedCompletedLift f hI (X := X) hx).surjective
    (a.symm (𝟙 _))
  have he : completedLiftH0 f hI hx k = 𝟙 _ := by
    unfold completedLiftH0
    rw [hk, ← homAddEquivOfIsLE_apply]
    exact a.apply_symm_apply _
  let v := completedLiftH0 f hI hY g
  have hh : k ≫ (R).map v = g := by
    apply (bijective_derivedCompletedLift f hI hY).injective
    apply (homAddEquivOfIsLE _).injective
    rw [homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply]
    change completedLiftH0 f hI hY (k ≫ (R).map v) = v
    rw [← completedLiftH0_post f hI hx k, he, Category.id_comp]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact ⟨k x, DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) x⟩

/-- Generation modulo one parameter suffices for surjectivity. -/
theorem epi_completedLiftH0_of_span {b : B} (hb : b ∈ I)
    (hd : (⊤ : Submodule B Y) ≤ Submodule.span B (Set.range (fun x ↦ (show Y from g x))) ⊔
      b • (⊤ : Submodule B Y)) : Epi (completedLiftH0 f hI hY g) := by
  have hx : IsDerivedComplete I ((H).obj U) :=
    derivedComplete_iff_isDerivedComplete_homology.mp
      (derivedComplete_derivedCompletion_obj _ _ _) 0
  exact (ModuleCat.epi_iff_surjective _).mpr (hx.surjective_of_le_range_sup_smul hY hb
    (completedLiftH0 f hI hY g).hom (hd.trans
      (sup_le_sup (span_le_range_completedLiftH0 f hI hY g) le_rfl)))

/-- A lower bound and bijectivity on H⁰ identify the derived extension. -/
theorem isIso_derivedCompletedLift_of_isoH0 (hu : (U).IsGE 0)
    [IsIso (completedLiftH0 f hI hY g)] : IsIso (derivedCompletedLift f hI hY g) := by
  apply isIso_derivedCompletedLift_of_isGE f hI hY g hu
  apply (isIso_homology_derivedCompletedLift_iff f hI hY g).mp
  exact (isIso_comp_right_iff _
    ((singleFunctorCompHomologyFunctorIso _ 0).hom.app Y)).mp
      (inferInstanceAs (IsIso (completedLiftH0 f hI hY g)))

end TauCeti
