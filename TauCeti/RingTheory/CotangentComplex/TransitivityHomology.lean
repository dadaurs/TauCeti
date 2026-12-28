/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.TransitivityMaps
public import TauCeti.RingTheory.CotangentComplex.HomologyNegOne
public import Mathlib.RingTheory.Kaehler.JacobiZariski
import TauCeti.RingTheory.Extension.Cotangent.Smooth

/-!
# Cotangent transitivity in degree minus one

The morphism of polynomial resolutions induced by a square respects the conormal description
of degree minus one. The second transitivity arrow therefore induces the canonical map of
first cotangent homology in the Jacobi–Zariski sequence.
-/

public section

noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented TauCeti HomologicalComplex

universe w w' u

namespace Algebra

section Square

variable {A A' B B' : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [Algebra A B] [Algebra A' B'] [Algebra A A'] [Algebra B B']
  [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']

/-- The presentation-independent identification of first cotangent homology is natural
for homomorphisms of formally smooth presentations over a square of rings. -/
lemma Extension.H1Cotangent.map_equivH1CotangentOfFormallySmooth_symm_square
    {P : Extension.{u} A B} {P' : Extension.{u} A' B'} [FormallySmooth A P.Ring]
    [FormallySmooth A' P'.Ring] (f : P.Hom P') (x : Algebra.H1Cotangent A B) :
    Extension.H1Cotangent.map f (P.equivH1CotangentOfFormallySmooth.symm x) =
      P'.equivH1CotangentOfFormallySmooth.symm (Algebra.H1Cotangent.map A A' B B' x) := by
  rw [P.equivH1CotangentOfFormallySmooth_symm_apply P.defaultHom,
    P'.equivH1CotangentOfFormallySmooth_symm_apply P'.defaultHom, Algebra.H1Cotangent.map,
    ← Extension.H1Cotangent.map_comp_apply, ← Extension.H1Cotangent.map_comp_apply,
    Extension.H1Cotangent.map_eq _ (P'.defaultHom.comp (Generators.defaultHom _ _).toExtensionHom)]

namespace CotangentComplex

variable (h : (algebraMap B B').comp (algebraMap A B) =
  (algebraMap A' B').comp (algebraMap A A'))

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] in
/-- The map of the degree-zero polynomial presentations induced by a commutative square. -/
@[expose] def resolutionExtensionMap : (resolutionExtension A B).Hom (resolutionExtension A' B') where
  toRingHom := ringMap (resolutionMap _ _ h) (op (.mk 0))
  toRingHom_algebraMap := (PolynomialResolution.isOver_squareMap (B := .of A B)
    (C := .of A' B') _ _ h).left_algebraMap _
  algebraMap_toRingHom := (PolynomialResolution.isOver_squareMap (B := .of A B)
    (C := .of A' B') _ _ h).augmentation (op (.mk 0))

omit [IsScalarTower A B B'] in
/-- On `1 ⊗ dq`, the map in degree minus one intertwines the conormal maps since it
preserves the two faces at `q`. -/
lemma modelMap_toConormal_D (q : (resolution A B).left.obj (op (.mk 1))) :
    (toConormal (resolutionAugmentation_zero_surjective A' B')).hom
      (((modelMap _ _ h).f (-1)).hom (D A B 1 q)) =
    Extension.Cotangent.map (resolutionExtensionMap h)
      ((toConormal (resolutionAugmentation_zero_surjective A B)).hom (D A B 1 q)) := by
  let φ := resolutionMap _ _ h
  have e (i : Fin 2) : ringMap φ (op (.mk 0)) (((resolution A B).left.δ i).hom q) =
      ((resolution A' B').left.δ i).hom (ringMap φ (op (.mk 1)) q) :=
    congrArg (fun ψ ↦ ψ.hom q) (φ.left.naturality (SimplexCategory.δ i).op)
  erw [modelMap_D _ _ h 1 q, D_def, D_def, toConormal_D, toConormal_D, Extension.Cotangent.map_mk]
  apply congrArg (Extension.Cotangent.mk (P := resolutionExtension A' B'))
  apply Subtype.ext
  exact ((map_sub (ringMap φ (op (.mk 0))) _ _).trans (congrArg₂ (· - ·) (e 0) (e 1))).symm

omit [IsScalarTower A B B'] in
/-- The degree minus one component of the map of models commutes with passage to the
conormal module. -/
lemma modelMap_toConormal (x : (model A B).X (-1)) :
    (toConormal (resolutionAugmentation_zero_surjective A' B')).hom
      (((modelMap _ _ h).f (-1)).hom x) =
    Extension.Cotangent.map (resolutionExtensionMap h)
      ((toConormal (resolutionAugmentation_zero_surjective A B)).hom x) := by
  let g : (model A B).X (-1) ⟶ ModuleCat.of B (resolutionExtension A' B').Cotangent :=
    (modelMap _ _ h).f (-1) ≫
      (ModuleCat.restrictScalars (algebraMap B B')).map
        (toConormal (resolutionAugmentation_zero_surjective A' B')) ≫
      (ModuleCat.restrictScalarsAlgebraMapIso (R := B) (S := B')
        (resolutionExtension A' B').Cotangent).hom
  have e (z : (model A B).X (-1)) : g.hom z =
      (toConormal (resolutionAugmentation_zero_surjective A' B')).hom
        (((modelMap _ _ h).f (-1)).hom z) :=
    ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := B) (S := B') _ _
  have hg : g = toConormal (resolutionAugmentation_zero_surjective A B) ≫
      ModuleCat.ofHom (R := B) (X := (resolutionExtension A B).Cotangent)
        (Extension.Cotangent.map (resolutionExtensionMap h)) := by
    apply differentialsComplex.X_hom_ext (P := resolution A B) (n := 1)
    intro q
    rw [← D_def A B 1 q]
    exact (e _).trans (modelMap_toConormal_D h q)
  exact (e x).symm.trans (ConcreteCategory.congr_hom hg x)

end CotangentComplex

end Square

namespace CotangentComplex

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

/-- The second transitivity map in degree minus one lifts the map on the conormal modules
of the degree-zero polynomial presentations. -/
lemma modelSecondMap_comp_toConormal :
    (modelSecondMap A B C).f (-1) ≫ toConormal (resolutionAugmentation_zero_surjective B C) =
      toConormal (resolutionAugmentation_zero_surjective A C) ≫
        ModuleCat.ofHom (R := C) (X := (resolutionExtension A C).Cotangent)
          (Extension.Cotangent.map (resolutionExtensionMap (secondMap_square A B C))) := by
  apply differentialsComplex.X_hom_ext (P := resolution A C) (n := 1)
  intro q
  rw [← D_def A C 1 q]
  have e := modelMap_toConormal_D (secondMap_square A B C) q
  erw [modelMap_D _ _ _ 1 q] at e
  exact (congrArg (toConormal (resolutionAugmentation_zero_surjective B C)).hom
    (modelSecondMap_D A B C 1 q)).trans e

variable [HasDerivedCategory.{w} (ModuleCat.{u} C)]

/-- In degree minus one the second transitivity map induces the canonical comparison
on first cotangent homology. -/
lemma homologyNegOne_secondMap :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (-1)).map (secondMap A B C) ≫
      (homologyNegOneIso B C).hom =
    (homologyNegOneIso A C).hom ≫ ModuleCat.ofHom (H1Cotangent.map A B C C) := by
  let f := modelSecondMap A B C
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) (-1)
  have he : e.inv.app (model A C) ≫
      (DerivedCategory.homologyFunctor _ (-1)).map (secondMap A B C) =
      homologyMap f (-1) ≫ e.inv.app (model B C) := by
    rw [secondMap_eq]
    exact (e.inv.naturality f).symm
  apply (cancel_epi (e.inv.app (model A C))).mp
  apply (cancel_epi ((model A C).homologyπ (-1))).mp
  erw [← Category.assoc (e.inv.app _), he, Category.assoc (homologyMap f _),
    homologyπ_naturality_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  apply (resolutionExtension B C).equivH1CotangentOfFormallySmooth.symm.injective
  apply Extension.h1Cotangentι_injective
  refine (ConcreteCategory.congr_hom (homologyπ_comp_homologyNegOneIso_hom B C)
    ((cyclesMap f (-1)).hom z)).trans ?_
  let g := resolutionExtensionMap (secondMap_square A B C)
  refine (ConcreteCategory.congr_hom
    ((cyclesMap_i_assoc f (-1) _).trans (congrArg ((model A C).iCycles (-1) ≫ ·)
      (modelSecondMap_comp_toConormal A B C))) z).trans ?_
  refine (congrArg (Extension.Cotangent.map g)
    (ConcreteCategory.congr_hom (homologyπ_comp_homologyNegOneIso_hom A C) z).symm).trans ?_
  exact congrArg Extension.h1Cotangentι
    (Extension.H1Cotangent.map_equivH1CotangentOfFormallySmooth_symm_square g _)

end CotangentComplex

end Algebra
