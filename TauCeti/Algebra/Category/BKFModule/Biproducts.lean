/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Category.BKFModule.Preadditive
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Finite biproducts of finite free Breuil–Kisin–Fargues modules

The localized Frobenius on a sum is the block sum of the localized Frobenii,
transported through the two scalar extensions. The projections and inclusions
are the ordinary ones on underlying modules.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.BKFModule

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A} {ϖ : A}


/-- A finite free module endowed with a localized Frobenius isomorphism. -/
@[expose] def ofFree (V : ModuleCat.{u} A) [Module.Finite A V] [Module.Free A V]
    (e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj V ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj V) : (isFree φ L ϖ).FullSubcategory :=
  haveI : Module.Projective A V := Module.Projective.of_free
  haveI := Module.finitePresentation_of_projective A V
  ⟨of V (Module.free_of_isLocalizedModule (.powers ϖ)
    (LocalizedModule.mkLinearMap (.powers ϖ) V)) e, ‹Module.Free A V›⟩

instance : HasZeroObject (isFree φ L ϖ).FullSubcategory where
  zero := by
    let Z := ModuleCat.of A PUnit.{u+1}
    have hZ := ModuleCat.isZero_of_subsingleton Z
    refine ⟨ofFree Z (((ModuleCat.extendScalars ((algebraMap A L).comp φ)).map_isZero hZ).iso
      ((ModuleCat.extendScalars (algebraMap A L)).map_isZero hZ)), ?_⟩
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ (hom_ext ((IsZero.iff_id_eq_zero Z).mp hZ))

variable (X Y : (isFree φ L ϖ).FullSubcategory)
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- The block sum of the two localized Frobenii. -/
@[expose] def freeDirectSum : (isFree φ L ϖ).FullSubcategory :=
  haveI : Module.Free A X.obj.carrier := X.property
  haveI : Module.Free A Y.obj.carrier := Y.property
  let e := (ModuleCat.biprodIsoProd X.obj.carrier Y.obj.carrier).symm.toLinearEquiv
  haveI := Module.Finite.equiv e
  haveI := Module.Free.of_equiv e
  ofFree (X.obj.carrier ⊞ Y.obj.carrier)
    ((ModuleCat.extendScalars ((algebraMap A L).comp φ)).mapBiprod _ _ ≪≫
      biprod.mapIso X.obj.linearization Y.obj.linearization ≪≫
      ((ModuleCat.extendScalars (algebraMap A L)).mapBiprod _ _).symm)

omit [Algebra A L] in
private theorem mapBiprod_fst (H : ModuleCat.{u} A ⥤ ModuleCat.{u} L) [H.Additive]
    (M N : ModuleCat.{u} A) : (H.mapBiprod M N).inv ≫ H.map biprod.fst = biprod.fst := by
  rw [Iso.inv_comp_eq]
  simp

omit [Algebra A L] in
private theorem mapBiprod_snd (H : ModuleCat.{u} A ⥤ ModuleCat.{u} L) [H.Additive]
    (M N : ModuleCat.{u} A) : (H.mapBiprod M N).inv ≫ H.map biprod.snd = biprod.snd := by
  rw [Iso.inv_comp_eq]
  simp

omit [Algebra A L] in
private theorem mapBiprod_inl (H : ModuleCat.{u} A ⥤ ModuleCat.{u} L) [H.Additive]
    (M N : ModuleCat.{u} A) : H.map biprod.inl ≫ (H.mapBiprod M N).hom = biprod.inl := by
  rw [← Iso.eq_comp_inv]
  simp

omit [Algebra A L] in
private theorem mapBiprod_inr (H : ModuleCat.{u} A ⥤ ModuleCat.{u} L) [H.Additive]
    (M N : ModuleCat.{u} A) : H.map biprod.inr ≫ (H.mapBiprod M N).hom = biprod.inr := by
  rw [← Iso.eq_comp_inv]
  simp

/-- The standard projection and inclusion maps for the direct sum. -/
@[expose] def freeBinaryBicone : BinaryBicone X Y where
  pt := freeDirectSum X Y
  fst := ObjectProperty.homMk (homMk biprod.fst (by
    simp only [freeDirectSum, ofFree, of_linearization, Iso.trans_hom, Iso.symm_hom,
      biprod.mapIso_hom]
    erw [Category.assoc, Category.assoc, mapBiprod_fst]
    erw [biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]
    rfl))
  snd := ObjectProperty.homMk (homMk biprod.snd (by
    simp only [freeDirectSum, ofFree, of_linearization, Iso.trans_hom, Iso.symm_hom,
      biprod.mapIso_hom]
    erw [Category.assoc, Category.assoc, mapBiprod_snd]
    erw [biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]
    rfl))
  inl := ObjectProperty.homMk (homMk biprod.inl (by
    simp only [freeDirectSum, ofFree, of_linearization, Iso.trans_hom, Iso.symm_hom,
      biprod.mapIso_hom]
    erw [← Category.assoc, mapBiprod_inl]
    erw [biprod.inl_map_assoc, Functor.mapBiprod_inv, biprod.inl_desc]
    rfl))
  inr := ObjectProperty.homMk (homMk biprod.inr (by
    simp only [freeDirectSum, ofFree, of_linearization, Iso.trans_hom, Iso.symm_hom,
      biprod.mapIso_hom]
    erw [← Category.assoc, mapBiprod_inr]
    erw [biprod.inr_map_assoc, Functor.mapBiprod_inv, biprod.inr_desc]
    rfl))
  inl_fst := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Inserter.comp_hom, ObjectProperty.FullSubcategory.id_hom, Inserter.id_hom]
    erw [homMk_hom_hom, homMk_hom_hom, biprod.inl_fst]
  inl_snd := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Inserter.comp_hom, ObjectProperty.zero_hom, Inserter.zero_hom]
    erw [homMk_hom_hom, homMk_hom_hom, biprod.inl_snd]
  inr_fst := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Inserter.comp_hom, ObjectProperty.zero_hom, Inserter.zero_hom]
    erw [homMk_hom_hom, homMk_hom_hom, biprod.inr_fst]
  inr_snd := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Inserter.comp_hom, ObjectProperty.FullSubcategory.id_hom, Inserter.id_hom]
    erw [homMk_hom_hom, homMk_hom_hom, biprod.inr_snd]

/-- The block sum is simultaneously a product and a coproduct. -/
def freeBinaryBiconeIsBilimit : (freeBinaryBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    apply ((isFree φ L ϖ).ι ⋙ forget φ L ϖ).map_injective
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id]
    simp only [Functor.comp_obj, ObjectProperty.ι_obj, Functor.comp_map,
      ObjectProperty.ι_map, forget_map]
    erw [homMk_hom_hom, homMk_hom_hom, homMk_hom_hom, homMk_hom_hom, biprod.total]
    rfl)

instance : HasBinaryBiproducts (isFree φ L ϖ).FullSubcategory where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk
    ⟨freeBinaryBicone X Y, freeBinaryBiconeIsBilimit X Y⟩

instance : HasFiniteBiproducts (isFree φ L ϖ).FullSubcategory :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := (isFree φ L ϖ).FullSubcategory)
  HasFiniteBiproducts.of_hasFiniteProducts

end TauCeti.BKFModule
