/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.PolynomialAlgebra
public import TauCeti.RingTheory.CotangentComplex.Polynomial
import TauCeti.Algebra.Homology.RightExact
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Base change of the cotangent complex

The comparison on polynomial resolutions commutes with augmentation to Kähler differentials.
For a pushout of rings the comparison of differentials is an isomorphism. This gives a
base change theorem for polynomial algebras over an arbitrary coefficient ring.
-/

public section

noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented TauCeti HomologicalComplex
open scoped ChangeOfRings

universe w w' u

namespace Algebra.CotangentComplex

variable {A A' B B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra A B] [Algebra A' B']

/-- The extended augmentation is a quasi-isomorphism in degree zero even for nonflat
changes of coefficients, by right exactness of extension of scalars. -/
instance quasiIsoAt_complexBaseChange_modelToKaehler
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (b : B →+* B') :
    QuasiIsoAt ((complexBaseChange b).map (modelToKaehler A B)) 0 :=
  HomologicalComplex.quasiIsoAt_map_of_zeros (ModuleCat.extendScalars b) _ _
    (((model A B).isZero_of_isStrictlyLE 0 _ (by simp)).eq_of_tgt _ _)
    (single_obj_d _ _ _ _ _) (single_obj_d _ _ _ _ _)

section Square

variable (a : A →+* A') (b : B →+* B')
  (h : b.comp (algebraMap A B) = (algebraMap A' B').comp a)

/-- On generators, the composite of the comparison and the augmentation sends
`1 ⊗ (1 ⊗ dx)` to `d(b(ε(x)))`. -/
lemma modelBaseChangeMap_comp_modelToKaehler_D (x : MvPolynomial B A) :
    (((modelBaseChangeMap a b h ≫ modelToKaehler A' B').f 0) ≫
      (singleObjXSelf (.up ℤ) 0 _).hom).hom ((1 : B') ⊗ₜ[B, b] D A B 0 x) =
      KaehlerDifferential.D A' B' (b (resolutionAugmentation A B 0 x)) := by
  have e := (PolynomialResolution.isOver_squareMap (B := .of A B) (C := .of A' B')
    a b h).augmentation (op (.mk 0)) x
  have hm := modelBaseChangeMap_D a b h 0 x
  erw [comp_f, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, hm,
    modelToKaehler_D, ← augmentation_zero]
  exact congrArg (KaehlerDifferential.D A' B') e

/-- The comparison on the differential models intertwines the augmentations with any map
on Kähler differentials sending `1 ⊗ dx` to `d(b(x))`. -/
lemma modelBaseChangeMap_comp_modelToKaehler
    (f : (ModuleCat.extendScalars b).obj (ModuleCat.of B Ω[B⁄A]) ⟶ ModuleCat.of B' Ω[B'⁄A'])
    (hf : ∀ x, f.hom ((1 : B') ⊗ₜ[B,b] KaehlerDifferential.D A B x) =
      KaehlerDifferential.D A' B' (b x)) :
    modelBaseChangeMap a b h ≫ modelToKaehler A' B' =
      (complexBaseChange b).map (modelToKaehler A B) ≫
        (singleMapHomologicalComplex (ModuleCat.extendScalars b) (.up ℤ) 0).hom.app _ ≫
          (single _ (.up ℤ) 0).map f := by
  apply to_single_hom_ext
  apply (cancel_mono (singleObjXSelf (.up ℤ) 0 _).hom).mp
  apply ((ModuleCat.extendRestrictScalarsAdj b).homEquiv _ _).injective
  apply differentialsComplex.X_hom_ext (P := resolution A B) (n := 0)
  intro x
  rw [← D_def]
  change (((modelBaseChangeMap a b h ≫ modelToKaehler A' B').f 0) ≫
    (singleObjXSelf (.up ℤ) 0 _).hom).hom ((1 : B') ⊗ₜ[B, b] D A B 0 x) =
    ((((complexBaseChange b).map (modelToKaehler A B) ≫
      (singleMapHomologicalComplex (ModuleCat.extendScalars b) (.up ℤ) 0).hom.app _ ≫
        (single _ (.up ℤ) 0).map f).f 0) ≫ (singleObjXSelf (.up ℤ) 0 _).hom).hom
      ((1 : B') ⊗ₜ[B, b] D A B 0 x)
  erw [modelBaseChangeMap_comp_modelToKaehler_D, comp_f, comp_f,
    singleMapHomologicalComplex_hom_app_self, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = (((ModuleCat.extendScalars b).map ((modelToKaehler A B).f 0)) ≫
    (ModuleCat.extendScalars b).map (singleObjXSelf (.up ℤ) 0 _).hom ≫ f).hom _
  rw [← Category.assoc, ← Functor.map_comp]
  change _ = f.hom ((1 : B') ⊗ₜ[B, b] (((modelToKaehler A B).f 0 ≫
    (singleObjXSelf (.up ℤ) 0 _).hom).hom (D A B 0 x)))
  erw [modelToKaehler_D, hf, augmentation_zero]

end Square

section Pushout

variable (A A' B B') [Algebra A A'] [Algebra B B'] [Algebra A B']
  [IsScalarTower A B B'] [IsScalarTower A A' B'] [Algebra.IsPushout A A' B B']

/-- The ordinary comparison of Kähler differentials of a pushout, with source written
using the module extension of scalars functor. -/
def kaehlerBaseChangeIso :
    (ModuleCat.extendScalars (algebraMap B B')).obj (ModuleCat.of B Ω[B⁄A]) ≅
      ModuleCat.of B' Ω[B'⁄A'] :=
  ModuleCat.extendScalarsAlgebraMapIso _ ≪≫
    (KaehlerDifferential.tensorKaehlerEquiv A A' B B').toModuleIso

/-- The base change isomorphism on differentials acts by the canonical map on generators. -/
@[simp]
lemma kaehlerBaseChangeIso_hom_tmul_D (t : B') (x : B) :
    (kaehlerBaseChangeIso A A' B B').hom.hom
      (t ⊗ₜ[B, algebraMap B B'] KaehlerDifferential.D A B x) =
      t • KaehlerDifferential.D A' B' (algebraMap B B' x) := by
  erw [kaehlerBaseChangeIso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
  exact KaehlerDifferential.tensorKaehlerEquiv_tmul_D A A' B B' t x

variable (h : (algebraMap B B').comp (algebraMap A B) =
  (algebraMap A' B').comp (algebraMap A A'))

/-- For a pushout of rings the comparison on the models lifts the ordinary isomorphism
of Kähler differentials. This identity does not require Tor independence. -/
lemma modelBaseChangeMap_comp_modelToKaehler_of_isPushout :
    modelBaseChangeMap (algebraMap A A') (algebraMap B B') h ≫ modelToKaehler A' B' =
      (complexBaseChange (algebraMap B B')).map (modelToKaehler A B) ≫
        (singleMapHomologicalComplex (ModuleCat.extendScalars (algebraMap B B'))
          (.up ℤ) 0).hom.app _ ≫
        (single _ (.up ℤ) 0).map (kaehlerBaseChangeIso A A' B B').hom :=
  modelBaseChangeMap_comp_modelToKaehler _ _ _ _ fun x ↦
    (kaehlerBaseChangeIso_hom_tmul_D A A' B B' 1 x).trans (one_smul _ _)

/-- For an ordinary pushout the comparison of models is always a quasi-isomorphism
in degree zero, independently of the higher Tor groups. -/
theorem quasiIsoAt_modelBaseChangeMap_zero_of_isPushout :
    QuasiIsoAt (modelBaseChangeMap (algebraMap A A') (algebraMap B B') h) 0 := by
  rw [← quasiIsoAt_iff_comp_right _ (modelToKaehler A' B') 0,
    modelBaseChangeMap_comp_modelToKaehler_of_isPushout A A' B B' h]
  infer_instance

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} B')]

/-- The canonical derived comparison for any pushout of rings induces an isomorphism
on degree-zero cohomology. -/
theorem isIso_homologyZero_baseChangeMap_of_isPushout :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B') 0).map
      (baseChangeMap (algebraMap A A') (algebraMap B B') h)) := by
  rw [baseChangeMap_eq]
  unfold CotangentComplex
  rw [Functor.map_comp, isIso_comp_left_iff]
  exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B') 0)
    (modelBaseChangeMap (algebraMap A A') (algebraMap B B') h)).2
      ((quasiIsoAt_iff_isIso_homologyMap _ _).mp
        (quasiIsoAt_modelBaseChangeMap_zero_of_isPushout A A' B B' h))

/-- Base change for a pushout in which the two cotangent complexes are computed by
Kähler differentials and the source module of differentials is flat. -/
theorem isIso_baseChangeMap_of_isIso_toKaehler [Module.Flat B Ω[B⁄A]]
    [IsIso (toKaehler A B)] [IsIso (toKaehler A' B')] :
    IsIso (baseChangeMap (algebraMap A A') (algebraMap B B') h) := by
  have : QuasiIso (modelToKaehler A B) :=
    (isIso_toKaehler_iff_quasiIso A B).mp inferInstance
  have : QuasiIso (modelToKaehler A' B') :=
    (isIso_toKaehler_iff_quasiIso A' B').mp inferInstance
  rw [baseChangeMap_eq]
  unfold CotangentComplex
  rw [isIso_comp_left_iff, DerivedCategory.isIso_Q_map_iff_quasiIso,
    ← quasiIso_iff_comp_right _ (modelToKaehler A' B'),
    modelBaseChangeMap_comp_modelToKaehler_of_isPushout A A' B B' h]
  infer_instance

end Pushout

section Polynomial

variable (A A') [Algebra A A']

attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra

/-- The canonical derived base change morphism for a polynomial ring in any set of
variables is an isomorphism for every change of coefficients. -/
theorem isIso_baseChangeMap_mvPolynomial (σ : Type u)
    [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial σ A))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (MvPolynomial σ A'))]
    (h : (algebraMap (MvPolynomial σ A) (MvPolynomial σ A')).comp
      (algebraMap A (MvPolynomial σ A)) =
      (algebraMap A' (MvPolynomial σ A')).comp (algebraMap A A')) :
    IsIso (baseChangeMap (algebraMap A A')
      (algebraMap (MvPolynomial σ A) (MvPolynomial σ A')) h) :=
  isIso_baseChangeMap_of_isIso_toKaehler A A' _ _ h

open Polynomial in
/-- The canonical derived base change morphism for a polynomial ring in one variable
is an isomorphism for every change of coefficients. -/
theorem isIso_baseChangeMap_polynomial
    [HasDerivedCategory.{w} (ModuleCat.{u} A[X])]
    [HasDerivedCategory.{w'} (ModuleCat.{u} A'[X])]
    (h : (algebraMap A[X] A'[X]).comp (algebraMap A A[X]) =
      (algebraMap A' A'[X]).comp (algebraMap A A')) :
    IsIso (baseChangeMap (algebraMap A A') (algebraMap A[X] A'[X]) h) := by
  have : Module.Free A[X] Ω[A[X]⁄A] :=
    Module.Free.of_equiv (KaehlerDifferential.polynomialEquiv A).symm
  exact isIso_baseChangeMap_of_isIso_toKaehler A A' _ _ h

end Polynomial

end Algebra.CotangentComplex
