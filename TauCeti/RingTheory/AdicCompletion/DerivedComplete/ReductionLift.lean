/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDerivedMap

-- Compute the adjoint defining the uncompleted scalar lift.
import all TauCeti.RingTheory.Prismatic.NygaardDerivedMap

/-!
# Degree zero of a derived scalar lift after further base change

For ring maps `R → A → C`, a semilinear map from an `R`-module to an
`A`-module induces a map of derived tensors over `C`. It is invertible
on H⁰ exactly when the ordinary base change of its adjoint is invertible.
We test both conditions against arbitrary discrete `C`-modules. This
does not require any vanishing of higher Tor groups.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

universe w w' v u

namespace TauCeti

open Prismatic.Nygaard

private theorem bijective_iff_of_square {X Y Z W : Type*}
    {s : X → Y} {t : Z → W} {e : X → Z} {f : Y → W}
    (he : Function.Bijective e) (hf : Function.Bijective f) (h : ∀ x, f (s x) = t (e x)) :
    Function.Bijective s ↔ Function.Bijective t := by
  rw [← hf.of_comp_iff' s, show f ∘ s = t ∘ e from funext h, he.of_comp_iff]

variable {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{v} (ModuleCat.{u} C)] (q : A →+* C)

local notation "H" => homologyFunctor (ModuleCat C) 0
local notation "D" => derivedExtendScalars q
local notation "S" => singleFunctor (ModuleCat C) 0
local notation "T" => singleFunctor (ModuleCat A) 0
local notation "V" => ModuleCat.restrictScalars q

/-- Testing invertibility on top cohomology after base change by maps to
discrete modules over the new ring. -/
theorem isIso_homology_reduction_iff {X Y : DerivedCategory (ModuleCat.{u} A)}
    [X.IsLE 0] [Y.IsLE 0] (k : X ⟶ Y) :
    IsIso ((H).map ((D).map k)) ↔ ∀ Z : ModuleCat.{u} C,
      Function.Bijective (fun t : Y ⟶ (T).obj ((V).obj Z) ↦ k ≫ t) := by
  have hx := isLE_derivedExtendScalars q X 0 inferInstance
  have hy := isLE_derivedExtendScalars q Y 0 inferInstance
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z ↦ ?_
  let a := (derivedExtendScalarsAdj q).homEquiv X ((S).obj Z)
  let b := (derivedExtendScalarsAdj q).homEquiv Y ((S).obj Z)
  let c := ((V).mapDerivedCategorySingleFunctor 0).app Z
  refine Iff.trans (b := Function.Bijective
      (fun t : (D).obj Y ⟶ (S).obj Z ↦ (D).map k ≫ t)) ?_ ?_
  · symm
    refine bijective_iff_of_square (homAddEquivOfIsLE (Y := (D).obj Y) (q := 0) Z).bijective
      (homAddEquivOfIsLE (Y := (D).obj X) (q := 0) Z).bijective fun t ↦ ?_
    simp only [homAddEquivOfIsLE_apply, Functor.map_comp, Category.assoc]
  · refine bijective_iff_of_square
      (b.trans ((Iso.refl Y).homCongr c)).bijective
      (a.trans ((Iso.refl X).homCongr c)).bijective fun t ↦ ?_
    change (𝟙 X) ≫ (derivedExtendScalarsAdj q).homEquiv _ _ ((D).map k ≫ t) ≫ c.hom =
      k ≫ (𝟙 Y) ≫ (derivedExtendScalarsAdj q).homEquiv _ _ t ≫ c.hom
    rw [Category.id_comp, Category.id_comp, Adjunction.homEquiv_naturality_left, Category.assoc]

variable {i : R →+* A} {X : ModuleCat.{u} R} {Y : ModuleCat.{u} A}
  (g : X ⟶ (ModuleCat.restrictScalars i).obj Y)

local notation "U" => ModuleCat.restrictScalars i
local notation "E" => (ModuleCat.extendScalars q : ModuleCat A ⥤ ModuleCat C)
local notation "F" => ModuleCat.extendRestrictScalarsAdj i

omit [HasDerivedCategory (ModuleCat C)] in
private theorem bijective_scalarLift (Z : ModuleCat.{u} A) :
    Function.Bijective (scalarLift (f := i) (X := X) (Y := Z)) := by
  let a := (derivedExtendScalarsAdj i).homEquiv ((singleFunctor _ 0).obj X) ((T).obj Z)
  let b := ((U).mapDerivedCategorySingleFunctor 0).app Z
  have h : Function.Bijective (fun t : X ⟶ (U).obj Z ↦ (singleFunctor _ 0).map t) :=
    ⟨(singleFunctor _ 0).map_injective, (singleFunctor _ 0).map_surjective⟩
  refine Function.Bijective.comp a.symm.bijective ?_
  have hk : Function.Bijective (fun t : (singleFunctor _ 0).obj X ⟶
      (singleFunctor _ 0).obj ((U).obj Z) ↦ t ≫ b.inv) :=
    (isIso_iff_yoneda_map_bijective b.inv).mp inferInstance _
  exact hk.comp h

omit [HasDerivedCategory (ModuleCat C)] in
private theorem scalarLift_post {Z : ModuleCat.{u} A} (k : Y ⟶ Z) :
    scalarLift g ≫ (T).map k = scalarLift (g ≫ (U).map k) := by
  apply ((derivedExtendScalarsAdj i).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, scalarLift, scalarLift, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (((U).mapDerivedCategorySingleFunctor 0).inv.naturality k).symm

/-- The derived comparison on degree zero is detected by the ordinary
base change of the adjoint module map. -/
theorem isIso_homology_reduction_scalarLift_iff :
    IsIso ((H).map ((D).map (scalarLift g))) ↔
      IsIso ((E).map (((F).homEquiv X Y).symm g)) := by
  have : ((transport (derivedExtendScalars i)).obj X).IsLE 0 :=
    isLE_derivedExtendScalars i ((singleFunctor _ 0).obj X) 0 inferInstance
  rw [isIso_homology_reduction_iff, isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z ↦ ?_
  refine Iff.trans (b := Function.Bijective
    (fun k : Y ⟶ (V).obj Z ↦ g ≫ (U).map k)) ?_ ?_
  · symm
    have h : Function.Bijective (fun k : Y ⟶ (V).obj Z ↦ (T).map k) :=
      ⟨(T).map_injective, (T).map_surjective⟩
    exact bijective_iff_of_square h (bijective_scalarLift (i := i) (X := X) ((V).obj Z))
      fun k ↦ (scalarLift_post g k).symm
  · symm
    let a := ModuleCat.extendRestrictScalarsAdj q
    refine bijective_iff_of_square (a.homEquiv Y Z).bijective
      ((a.homEquiv ((ModuleCat.extendScalars i).obj X) Z).trans
        ((F).homEquiv X ((V).obj Z))).bijective fun t ↦ ?_
    dsimp only [Equiv.trans_apply]
    rw [a.homEquiv_naturality_left, (F).homEquiv_naturality_right, Equiv.apply_symm_apply]

end TauCeti
