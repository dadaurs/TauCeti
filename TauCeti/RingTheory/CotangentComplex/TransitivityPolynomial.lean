/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.TransitivityMaps
public import TauCeti.RingTheory.CotangentComplex.TowerDifferentials
import TauCeti.Algebra.MvPolynomial.Retract
import TauCeti.CategoryTheory.Triangulated.Splitting
import TauCeti.RingTheory.CotangentComplex.BaseChange
import TauCeti.RingTheory.Smooth.Retract

/-!
# The cotangent transitivity triangle for towers of polynomial algebras

The two transitivity maps lift the canonical sequence of Kähler differentials. For a tower
of polynomial extensions, or more generally of retracts of polynomial extensions, this
identifies the cotangent triangle with the split triangle of Kähler differentials placed
in degree zero. No choice of a splitting enters either of the first two maps.
-/

public section

noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented TauCeti HomologicalComplex
open scoped TensorProduct

universe w w' u v v'

namespace Algebra.CotangentComplex

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

/-- The augmentation of the extended model to the extended module of differentials. -/
def modelFirstToKaehler :
    (complexBaseChange (algebraMap B C)).obj (model A B) ⟶
      (single _ (.up ℤ) 0).obj (ModuleCat.of C (C ⊗[B] Ω[B⁄A])) :=
  (complexBaseChange (algebraMap B C)).map (modelToKaehler A B) ≫
    (singleMapHomologicalComplex (ModuleCat.extendScalars (algebraMap B C))
      (.up ℤ) 0).hom.app _ ≫
    (single _ (.up ℤ) 0).map (ModuleCat.extendScalarsAlgebraMapIso _).hom

/-- The first map lifts `c ⊗ db ↦ c d(b)`. -/
lemma modelFirstMap_comp_modelToKaehler :
    modelFirstMap A B C ≫ modelToKaehler A C =
      modelFirstToKaehler A B C ≫ (single _ (.up ℤ) 0).map
        (ModuleCat.ofHom (KaehlerDifferential.mapBaseChange A B C)) := by
  rw [modelFirstMap, modelFirstToKaehler, Category.assoc, Category.assoc, ← Functor.map_comp]
  apply modelBaseChangeMap_comp_modelToKaehler
  intro b
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.extendScalarsAlgebraMapIso_hom_tmul,
    ModuleCat.hom_ofHom, KaehlerDifferential.mapBaseChange_tmul, one_smul,
    KaehlerDifferential.map_D]

/-- The second map lifts the quotient that kills differentials of elements of `B`. -/
lemma modelSecondMap_comp_modelToKaehler :
    modelSecondMap A B C ≫ modelToKaehler B C =
      modelToKaehler A C ≫ (single _ (.up ℤ) 0).map
        (ModuleCat.ofHom (KaehlerDifferential.map A B C C)) := by
  apply to_single_hom_ext
  apply (cancel_mono (singleObjXSelf (.up ℤ) 0 _).hom).mp
  apply differentialsComplex.X_hom_ext (P := resolution A C) (n := 0)
  intro x
  have e := (PolynomialResolution.isOver_squareMap (B := .of A C) (C := .of B C)
    (algebraMap A B) (RingHom.id C) (secondMap_square A B C)).augmentation (op (.mk 0)) x
  simp only [comp_f, single_map_f_self, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← D_def A C 0 x]
  change ((modelToKaehler B C).f 0 ≫ (singleObjXSelf (.up ℤ) 0 _).hom).hom
      (((modelSecondMap A B C).f 0).hom (D A C 0 x)) =
    KaehlerDifferential.map A B C C
      (((modelToKaehler A C).f 0 ≫ (singleObjXSelf (.up ℤ) 0 _).hom).hom (D A C 0 x))
  erw [modelSecondMap_D A B C 0 x, modelToKaehler_D B C, modelToKaehler_D A C,
    ← augmentation_zero (A := B) (B := C), ← augmentation_zero (A := A) (B := C),
    KaehlerDifferential.map_D]
  exact congrArg (KaehlerDifferential.D B C) e

omit [IsScalarTower A B C] [Algebra A C] in
/-- A quasi-isomorphism to a flat differential module remains one after extending scalars. -/
instance quasiIso_modelFirstToKaehler [QuasiIso (modelToKaehler A B)] [Module.Flat B Ω[B⁄A]] :
    QuasiIso (modelFirstToKaehler A B C) := by
  unfold modelFirstToKaehler
  infer_instance

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} C)]

open Pretriangulated

/-- The first two arrows of transitivity, as a short complex in the derived category. -/
@[expose] def transitivitySequence : ShortComplex (DerivedCategory (ModuleCat.{u} C)) :=
  ShortComplex.mk (firstMap A B C) (secondMap A B C) (firstMap_comp_secondMap A B C)

/-- The augmentation of the transitivity sequence to the Kähler sequence in degree zero. -/
def transitivityToKaehler :
    transitivitySequence A B C ⟶
      (tensorDifferentials.kaehlerTower A B C).map (DerivedCategory.singleFunctor _ 0) := by
  refine ShortComplex.homMk
    ((derivedExtendScalarsKFlatIso (algebraMap B C) (model A B)).hom ≫
      DerivedCategory.Q.map (modelFirstToKaehler A B C))
    (DerivedCategory.Q.map (modelToKaehler A C))
    (DerivedCategory.Q.map (modelToKaehler B C)) ?_ ?_
  · change (_ ≫ DerivedCategory.Q.map (modelFirstToKaehler A B C)) ≫
        DerivedCategory.Q.map ((single _ (.up ℤ) 0).map
          (ModuleCat.ofHom (KaehlerDifferential.mapBaseChange A B C))) =
      firstMap A B C ≫ DerivedCategory.Q.map (modelToKaehler A C)
    erw [firstMap_eq, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      modelFirstMap_comp_modelToKaehler]
  · change DerivedCategory.Q.map (modelToKaehler A C) ≫
        DerivedCategory.Q.map ((single _ (.up ℤ) 0).map
          (ModuleCat.ofHom (KaehlerDifferential.map A B C C))) =
      secondMap A B C ≫ DerivedCategory.Q.map (modelToKaehler B C)
    erw [secondMap_eq, ← Functor.map_comp, ← Functor.map_comp, modelSecondMap_comp_modelToKaehler]

omit [IsScalarTower A B C] [Algebra A C]
  [HasDerivedCategory.{w} (ModuleCat.{u} B)] [HasDerivedCategory.{w'} (ModuleCat.{u} C)] in
/-- The left augmentation always induces an isomorphism in degree zero. -/
instance quasiIsoAt_modelFirstToKaehler_zero : QuasiIsoAt (modelFirstToKaehler A B C) 0 := by
  unfold modelFirstToKaehler
  infer_instance

private lemma isIso_homologyZero_Q_map {K L : CochainComplex (ModuleCat.{u} C) ℤ}
    (f : K ⟶ L) [QuasiIsoAt f 0] :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map f)) :=
  (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ 0) f).2
    ((quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance)

/-- Degree-zero cohomology of the transitivity sequence is the canonical Kähler sequence,
with no smoothness or flatness assumptions. -/
def transitivityHomologyZeroIso :
    (transitivitySequence A B C).map (DerivedCategory.homologyFunctor _ 0) ≅
      tensorDifferentials.kaehlerTower A B C := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0
  have : IsIso (H.mapShortComplex.map (transitivityToKaehler A B C)) := by
    refine (ShortComplex.isIso_iff _).mpr ⟨?_, ?_, ?_⟩
    · change IsIso (H.map ((derivedExtendScalarsKFlatIso (algebraMap B C) (model A B)).hom ≫
        DerivedCategory.Q.map (modelFirstToKaehler A B C)))
      rw [Functor.map_comp, isIso_comp_left_iff]
      exact isIso_homologyZero_Q_map C (modelFirstToKaehler A B C)
    · exact isIso_homologyZero_Q_map C (modelToKaehler A C)
    · exact isIso_homologyZero_Q_map C (modelToKaehler B C)
  exact asIso (H.mapShortComplex.map (transitivityToKaehler A B C)) ≪≫
    (tensorDifferentials.kaehlerTower A B C).mapNatIso
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0)

/-- The transitivity sequence is exact on degree-zero cohomology. -/
theorem transitivityHomologyZero_exact :
    ((transitivitySequence A B C).map (DerivedCategory.homologyFunctor _ 0)).Exact :=
  (ShortComplex.exact_iff_of_iso (transitivityHomologyZeroIso A B C)).2
    (tensorDifferentials.kaehlerTower_exact A B C)

/-- If the three cotangent complexes are computed by ordinary differentials, the lower
differential module is flat and the upper algebra is formally smooth, then the two canonical
maps give a distinguished triangle with zero connecting morphism. -/
theorem distinguished_of_isIso_toKaehler [Module.Flat B Ω[B⁄A]] [FormallySmooth B C]
    [IsIso (toKaehler A B)] [IsIso (toKaehler A C)] [IsIso (toKaehler B C)] :
    Triangle.mk (firstMap A B C) (secondMap A B C) 0 ∈ distTriang _ := by
  have : QuasiIso (modelToKaehler A B) := (isIso_toKaehler_iff_quasiIso A B).mp inferInstance
  have : QuasiIso (modelToKaehler A C) := (isIso_toKaehler_iff_quasiIso A C).mp inferInstance
  have : QuasiIso (modelToKaehler B C) := (isIso_toKaehler_iff_quasiIso B C).mp inferInstance
  have : IsIso (transitivityToKaehler A B C) := by
    refine (ShortComplex.isIso_iff _).mpr ⟨?_, ?_, ?_⟩
    · change IsIso ((derivedExtendScalarsKFlatIso (algebraMap B C) (model A B)).hom ≫
        DerivedCategory.Q.map (modelFirstToKaehler A B C))
      infer_instance
    · exact inferInstanceAs (IsIso (DerivedCategory.Q.map (modelToKaehler A C)))
    · exact inferInstanceAs (IsIso (DerivedCategory.Q.map (modelToKaehler B C)))
  exact (((tensorDifferentials.kaehlerTowerSplitting A B C).map
    (DerivedCategory.singleFunctor _ 0)).ofIso
      (asIso (transitivityToKaehler A B C)).symm).distinguished

variable {A B C} in
/-- **Transitivity for a tower of retracts of polynomial algebras.** The polynomial
presentations may use arbitrary sets of variables. -/
theorem distinguished_of_retracts {σ : Type v} {τ : Type v'}
    (i : B →ₐ[A] MvPolynomial σ A) (r : MvPolynomial σ A →ₐ[A] B) (h : r.comp i = .id A B)
    (j : C →ₐ[B] MvPolynomial τ B) (s : MvPolynomial τ B →ₐ[B] C) (k : s.comp j = .id B C) :
    Triangle.mk (firstMap A B C) (secondMap A B C) 0 ∈ distTriang _ := by
  obtain ⟨p, q, hp⟩ := i.exists_retract_mvPolynomial_comp r h j s k
  have := FormallySmooth.of_retract i r h
  have := FormallySmooth.of_retract j s k
  have := i.isIso_toKaehler_of_retract r h
  have := j.isIso_toKaehler_of_retract s k
  have := p.isIso_toKaehler_of_retract q hp
  exact distinguished_of_isIso_toKaehler A B C

end Algebra.CotangentComplex
