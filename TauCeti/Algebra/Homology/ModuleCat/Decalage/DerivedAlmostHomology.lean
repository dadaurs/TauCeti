/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Derived

/-!
# Cohomology of derived principal décalage

The cohomology of derived décalage is naturally the quotient of the original
cohomology by its f-torsion. We descend the quotient maps from functorial
cellular resolutions, so naturality holds for arbitrary derived morphisms.
-/

public noncomputable section

open CategoryTheory CochainComplex

universe w u

namespace DerivedCategory

variable {R : Type u} [CommRing R] {f : R} (hf : IsRegular f) (n : ℤ)

local notation "Hc" => HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n

private def resolvedHomologyToDecalage :
    moduleCellularResolution R ⋙ Hc ⟶ resolvedPrincipalDecalage hf ⋙ Hc where
  app K := ((moduleCellularResolution R).obj K).homologyToPrincipalDecalage f
    (isSMulRegular_moduleCellularResolution_X hf K) n
  naturality K L φ :=
    homologyMap_comp_homologyToPrincipalDecalage
      (isSMulRegular_moduleCellularResolution_X hf K)
      (isSMulRegular_moduleCellularResolution_X hf L)
      ((moduleCellularResolution R).map φ) n

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

local notation "H" => homologyFunctor (ModuleCat R) n
local notation "E" => principalDecalage hf

private def cellularHomologyIso :
    moduleCellularResolution R ⋙ Hc ≅ Q ⋙ H :=
  NatIso.ofComponents (fun K ↦ by
    have := quasiIso_moduleCellularResolutionπ K
    exact asIso (HomologicalComplex.homologyMap ((moduleCellularResolutionπ R).app K) n))
    (by
      intro K L φ
      simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, asIso_hom]
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        (moduleCellularResolutionπ R).naturality, Functor.id_map]) ≪≫
    (homologyFunctorFactors (ModuleCat.{u} R) n).symm

private def decalageHomologyIso :
    Q ⋙ E ⋙ H ≅ resolvedPrincipalDecalage hf ⋙ Hc :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (principalDecalageResolutionIso hf) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (homologyFunctorFactors _ n)

/-- Canonical map from cohomology to the cohomology of derived principal décalage. -/
def homologyToPrincipalDecalage : H ⟶ E ⋙ H :=
  (Localization.fullyFaithfulWhiskeringLeft Q
    (HomologicalComplex.quasiIso _ (.up ℤ)) (ModuleCat.{u} R)).preimage
      ((cellularHomologyIso n).inv ≫ resolvedHomologyToDecalage hf n ≫
        (decalageHomologyIso hf n).inv)

private lemma homologyToDecalage_app_Q (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (homologyToPrincipalDecalage hf n).app (Q.obj K) =
      (cellularHomologyIso n).inv.app K ≫
      (resolvedHomologyToDecalage hf n).app K ≫ (decalageHomologyIso hf n).inv.app K :=
  NatTrans.congr_app ((Localization.fullyFaithfulWhiskeringLeft Q
    (HomologicalComplex.quasiIso _ (.up ℤ)) (ModuleCat.{u} R)).map_preimage
      (X := H) (Y := E ⋙ H) ((cellularHomologyIso n).inv ≫
        resolvedHomologyToDecalage hf n ≫ (decalageHomologyIso hf n).inv)) K

private lemma homologyToDecalage_model (X : DerivedCategory (ModuleCat.{u} R)) :
    ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) f)
      (a : (H).obj X ≅ K.homology n)
      (b : (E ⋙ H).obj X ≅ (K.principalDecalage f hK).homology n),
      (homologyToPrincipalDecalage hf n).app X =
        a.hom ≫ K.homologyToPrincipalDecalage f hK n ≫ b.inv := by
  let K := Q.objPreimage X
  let s : Q.obj K ≅ X := Q.objObjPreimageIso X
  refine ⟨(moduleCellularResolution R).obj K, isSMulRegular_moduleCellularResolution_X hf K,
    (H).mapIso s.symm ≪≫ (cellularHomologyIso n).symm.app K,
    (E ⋙ H).mapIso s.symm ≪≫ (decalageHomologyIso hf n).app K, ?_⟩
  have h := (homologyToPrincipalDecalage hf n).naturality s.inv
  rw [homologyToDecalage_app_Q] at h
  change _ = ((H).map s.inv ≫ (cellularHomologyIso n).inv.app K) ≫
    (resolvedHomologyToDecalage hf n).app K ≫
      (decalageHomologyIso hf n).inv.app K ≫ (E ⋙ H).map s.hom
  rw [Category.assoc, ← Category.assoc ((resolvedHomologyToDecalage hf n).app K),
    ← Category.assoc ((cellularHomologyIso n).inv.app K), ← Category.assoc,
    h, Category.assoc,
    ← Functor.map_comp, s.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

lemma homologyToPrincipalDecalage_surjective (X : DerivedCategory (ModuleCat.{u} R)) :
    Function.Surjective ((homologyToPrincipalDecalage hf n).app X) := by
  obtain ⟨K, hK, a, b, h⟩ := homologyToDecalage_model hf n X
  rw [h]
  intro y
  obtain ⟨x, hx⟩ := K.homologyToPrincipalDecalage_surjective hK n (b.hom y)
  refine ⟨a.inv x, ?_⟩
  rw [ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.comp_apply, hx,
    Iso.hom_inv_id_apply]

lemma homologyToPrincipalDecalage_apply_eq_zero_iff {X : DerivedCategory (ModuleCat.{u} R)}
    (x : (H).obj X) :
    (homologyToPrincipalDecalage hf n).app X x = 0 ↔ f • x = 0 := by
  obtain ⟨K, hK, a, b, h⟩ := homologyToDecalage_model hf n X
  have ha := (ModuleCat.mono_iff_injective a.hom).mp inferInstance
  have hb := (ModuleCat.mono_iff_injective b.inv).mp inferInstance
  rw [h, ModuleCat.comp_apply, ModuleCat.comp_apply, ← map_zero (ConcreteCategory.hom b.inv),
    hb.eq_iff,
    CochainComplex.homologyToPrincipalDecalage_apply_eq_zero_iff, ← map_smul,
    ← map_zero (ConcreteCategory.hom a.hom), ha.eq_iff]

lemma ker_homologyToPrincipalDecalage (X : DerivedCategory (ModuleCat.{u} R)) :
    LinearMap.ker ((homologyToPrincipalDecalage hf n).app X).hom =
      Submodule.torsionBy R ((H).obj X) f := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_torsionBy_iff]
  exact homologyToPrincipalDecalage_apply_eq_zero_iff hf n x

/-- Cohomology of derived principal décalage is the quotient by f-torsion. -/
def homologyPrincipalDecalageEquiv (X : DerivedCategory (ModuleCat.{u} R)) :
    ((H).obj X ⧸ Submodule.torsionBy R ((H).obj X) f) ≃ₗ[R] (H).obj ((E).obj X) :=
  (Submodule.quotEquivOfEq _ _ (ker_homologyToPrincipalDecalage hf n X).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (homologyToPrincipalDecalage_surjective hf n X))

@[simp]
lemma homologyPrincipalDecalageEquiv_mk {X : DerivedCategory (ModuleCat.{u} R)} (x : (H).obj X) :
    homologyPrincipalDecalageEquiv hf n X (Submodule.Quotient.mk x) =
      (homologyToPrincipalDecalage hf n).app X x := by
  simp [homologyPrincipalDecalageEquiv, LinearMap.quotKerEquivOfSurjective]

@[reassoc]
lemma homologyMap_comp_homologyToPrincipalDecalage {X Y : DerivedCategory (ModuleCat.{u} R)}
    (g : X ⟶ Y) :
    (H).map g ≫ (homologyToPrincipalDecalage hf n).app Y =
      (homologyToPrincipalDecalage hf n).app X ≫ (H).map ((E).map g) :=
  (homologyToPrincipalDecalage hf n).naturality g

lemma homologyMap_comp_homologyToPrincipalDecalage_apply
    {X Y : DerivedCategory (ModuleCat.{u} R)} (g : X ⟶ Y) (x : (H).obj X) :
    (homologyToPrincipalDecalage hf n).app Y ((H).map g x) =
      (H).map ((E).map g) ((homologyToPrincipalDecalage hf n).app X x) :=
  ConcreteCategory.congr_hom (homologyMap_comp_homologyToPrincipalDecalage hf n g) x

end DerivedCategory
