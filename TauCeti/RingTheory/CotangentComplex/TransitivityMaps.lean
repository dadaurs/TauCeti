/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.BaseChangeMap

/-!
# The two cotangent transitivity maps

For a tower `A → B → C` the first map is induced by changing the target from `B` to `C`,
and the second by changing the base from `A` to `B`. We construct both on the differential
models and identify their images in the derived category. The composite vanishes in the
derived category by factoring the composite square through `B → B`.

If either map of rings is the identity, the triangle given by these arrows and the zero
connecting morphism is distinguished.
-/

public section

noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented TauCeti

universe w w' u

namespace Algebra.CotangentComplex

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- The first transitivity square changes the target of the algebra map. -/
lemma firstMap_square :
    (algebraMap B C).comp (algebraMap A B) = (algebraMap A C).comp (RingHom.id A) :=
  (IsScalarTower.algebraMap_eq A B C).symm

/-- The second transitivity square changes its source. -/
lemma secondMap_square :
    (RingHom.id C).comp (algebraMap A C) = (algebraMap B C).comp (algebraMap A B) :=
  IsScalarTower.algebraMap_eq A B C

/-- The chain map representing `C ⊗^L_B L_(B/A) → L_(C/A)`. -/
@[expose] def modelFirstMap : (complexBaseChange (algebraMap B C)).obj (model A B) ⟶ model A C :=
  modelBaseChangeMap (RingHom.id A) (algebraMap B C) (firstMap_square A B C)

open scoped ChangeOfRings in
/-- The first map sends `c ⊗ x` to `c` times the image of `x` under the semilinear map. -/
lemma modelFirstMap_tmul (i : ℤ) (c : C) (x : (model A B).X i) :
    ((modelFirstMap A B C).f i).hom (c ⊗ₜ[B, algebraMap B C] x) =
      HSMul.hSMul (α := C) (β := (model A C).X i) c
        (((modelMap (RingHom.id A) (algebraMap B C) (firstMap_square A B C)).f i).hom x) :=
  modelBaseChangeMap_tmul _ _ _ i c x

open scoped ChangeOfRings in
/-- The first map on differentials of elements of the standard resolution. -/
lemma modelFirstMap_D (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))) :
    ((modelFirstMap A B C).f (-n)).hom ((1 : C) ⊗ₜ[B, algebraMap B C] D A B n x) =
      D A C n (ringMap (resolutionMap (RingHom.id A) (algebraMap B C)
        (firstMap_square A B C)) (op (.mk n)) x) :=
  modelBaseChangeMap_D _ _ _ n x

/-- The chain map representing `L_(C/A) → L_(C/B)`, with the identity restriction removed. -/
def modelSecondMap : model A C ⟶ model B C :=
  modelMap (algebraMap A B) (RingHom.id C) (secondMap_square A B C) ≫
    (NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsId C).hom (.up ℤ)).app
      (model B C) ≫
    (Functor.mapHomologicalComplexIdIso _ _).hom.app (model B C)

/-- The second map on differentials of elements of the standard resolution. -/
lemma modelSecondMap_D (n : ℕ) (x : (resolution A C).left.obj (op (.mk n))) :
    ((modelSecondMap A B C).f (-n)).hom (D A C n x) =
      D B C n (ringMap (resolutionMap (algebraMap A B) (RingHom.id C)
        (secondMap_square A B C)) (op (.mk n)) x) :=
  modelMap_D (algebraMap A B) (RingHom.id C) (secondMap_square A B C) n x

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} C)]

/-- The first cotangent transitivity map, induced by `(A → B) → (A → C)`. -/
def firstMap : (derivedExtendScalars (algebraMap B C)).obj (CotangentComplex A B) ⟶
    CotangentComplex A C :=
  baseChangeMap (RingHom.id A) (algebraMap B C) (firstMap_square A B C)

/-- The first map is represented by the scalar extension of the differential model. -/
lemma firstMap_eq : firstMap A B C =
    (derivedExtendScalarsKFlatIso (algebraMap B C) (model A B)).hom ≫
      DerivedCategory.Q.map (modelFirstMap A B C) :=
  baseChangeMap_eq _ _ _

/-- The second cotangent transitivity map, induced by `(A → C) → (B → C)`. -/
def secondMap : CotangentComplex A C ⟶ CotangentComplex B C :=
  map (algebraMap A B) (RingHom.id C) (secondMap_square A B C) ≫
    (restrictScalarsIdMapDerivedCategoryIso C).hom.app (CotangentComplex B C)

omit [HasDerivedCategory.{w} (ModuleCat.{u} B)] in
/-- The second map is represented by the chain map changing the base ring. -/
lemma secondMap_eq : secondMap A B C = DerivedCategory.Q.map (modelSecondMap A B C) := by
  simp only [secondMap, map_def, restrictScalarsIdMapDerivedCategoryIso_def, CotangentComplex,
    NatIso.mapDerivedCategoryToId_hom_app_Q_obj, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, modelSecondMap]

/-- The two transitivity morphisms compose to zero in `D(C)`. The underlying composite square
admits the diagonal filler `𝟙 B`. -/
@[reassoc (attr := simp)]
lemma firstMap_comp_secondMap : firstMap A B C ≫ secondMap A B C = 0 := by
  let b := algebraMap B C
  let i := RingHom.id C
  have h : (i.comp b).comp (algebraMap A B) =
      (algebraMap B C).comp ((algebraMap A B).comp (RingHom.id A)) := rfl
  have hz := map_eq_zero_of_lift _ _ h (RingHom.id B) rfl rfl
  rw [map_comp (RingHom.id A) b (firstMap_square A B C) (algebraMap A B) i
    (secondMap_square A B C) h, ← Category.assoc, ← Category.assoc,
    ← NatIso.mapDerivedCategory_inv] at hz
  have hz' := (cancel_mono ((NatIso.mapDerivedCategory
    (ModuleCat.restrictScalarsComp.{u} b i)).inv.app (CotangentComplex B C))).mp
    (hz.trans Limits.zero_comp.symm)
  have hz'' := (cancel_mono ((Functor.mapDerivedCategoryCompIso
    (ModuleCat.restrictScalars.{u} i) (ModuleCat.restrictScalars.{u} b)).hom.app
      (CotangentComplex B C))).mp (hz'.trans Limits.zero_comp.symm)
  apply ((derivedExtendScalarsAdj b).homEquiv _ _).injective
  rw [firstMap, secondMap, Adjunction.homEquiv_naturality_right, homEquiv_baseChangeMap,
    Functor.map_comp, ← Category.assoc, hz'', Limits.zero_comp, Adjunction.homEquiv_unit,
    Functor.map_zero, Limits.comp_zero]

section Identity

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- When the lower map is the identity, the source of the first arrow vanishes. -/
lemma isZero_firstMap_source_self :
    Limits.IsZero ((derivedExtendScalars (algebraMap R S)).obj (CotangentComplex R R)) :=
  (derivedExtendScalars (algebraMap R S)).map_isZero (isZero_self R)

@[simp]
lemma firstMap_self_left : firstMap R R S = 0 :=
  (isZero_firstMap_source_self R S).eq_of_src _ _

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
@[simp]
lemma secondMap_self_left : secondMap R R S = 𝟙 (CotangentComplex R S) :=
  map_id (A := R) (B := S) rfl

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- When the upper map is the identity the first transitivity map is the unit comparison. -/
lemma firstMap_self_right : firstMap R S S =
    (derivedExtendScalarsId S).hom.app (CotangentComplex R S) :=
  baseChangeMap_id (A := R) (B := S) rfl

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
instance isIso_firstMap_self_right : IsIso (firstMap R S S) := by
  rw [firstMap_self_right]
  infer_instance

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
@[simp]
lemma secondMap_self_right : secondMap R S S = 0 :=
  (isZero_self S).eq_of_tgt _ _

open Pretriangulated

/-- The transitivity triangle for `R → R → S`. -/
theorem distinguished_self_left :
    Triangle.mk (firstMap R R S) (secondMap R R S) 0 ∈ distTriang _ := by
  apply (Triangle.distinguished_iff_of_isZero₁ _ (isZero_firstMap_source_self R S)).2
  change IsIso (secondMap R R S)
  rw [secondMap_self_left]
  infer_instance

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The transitivity triangle for `R → S → S`. -/
theorem distinguished_self_right :
    Triangle.mk (firstMap R S S) (secondMap R S S) 0 ∈ distTriang _ := by
  apply (Triangle.distinguished_iff_of_isZero₃ _ (isZero_self S)).2
  exact isIso_firstMap_self_right R S

end Identity

end Algebra.CotangentComplex
