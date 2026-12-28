/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalarsComp
public import TauCeti.RingTheory.CotangentComplex.Polynomial
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Composition and vanishing of cotangent base change maps

The adjunction with restriction of scalars transports the composition law for `map` to a
composition law for `baseChangeMap`, using the canonical comparison between iterated and
composite derived extension of scalars. A square admitting a diagonal filler `B → A'` induces
the zero morphism, since it factors through the identity of `B`.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe w w' w'' u

namespace Algebra.CotangentComplex

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {A' B' : Type u} [CommRing A'] [CommRing B'] [Algebra A' B']
  {A'' B'' : Type u} [CommRing A''] [CommRing B''] [Algebra A'' B'']
  (a : A →+* A') (b : B →+* B') (h : b.comp (algebraMap A B) = (algebraMap A' B').comp a)
  (a' : A' →+* A'') (b' : B' →+* B'')
  (h' : b'.comp (algebraMap A' B') = (algebraMap A'' B'').comp a')

open scoped ChangeOfRings in
/-- The linearized map acts on a simple tensor by multiplying the image under the semilinear
map by its coefficient. -/
lemma modelBaseChangeMap_tmul (i : ℤ) (t : B') (x : (model A B).X i) :
    ((modelBaseChangeMap a b h).f i).hom (t ⊗ₜ[B, b] x) =
      HSMul.hSMul (α := B') (β := (model A' B').X i) t (((modelMap a b h).f i).hom x) := by
  erw [← ModuleCat.ExtendScalars.smul_one_tmul b (M := (model A B).X i) t x, map_smul]
  rw [modelBaseChangeMap_def, Adjunction.mapHomologicalComplex_homEquiv_symm_f,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul]

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} B')]
  [HasDerivedCategory.{w''} (ModuleCat.{u} B'')]

/-- Base change along the identity square is the canonical identification. -/
lemma baseChangeMap_id (h : (RingHom.id B).comp (algebraMap A B) =
      (algebraMap A B).comp (RingHom.id A)) :
    baseChangeMap (RingHom.id A) (RingHom.id B) h =
      (derivedExtendScalarsId B).hom.app (CotangentComplex A B) := by
  apply ((derivedExtendScalarsAdj (RingHom.id B)).homEquiv _ _).injective
  rw [homEquiv_baseChangeMap, Adjunction.homEquiv_unit, unit_derivedExtendScalarsId_hom_app,
    derivedExtendScalarsIdAdj_unit_app]
  rw [← cancel_mono ((restrictScalarsIdMapDerivedCategoryIso B).hom.app (CotangentComplex A B)),
    map_id, Iso.inv_hom_id_app]
  rfl

/-- Base change along a composite of squares is the composite of the two base change maps,
after the canonical identification of the sources. -/
lemma baseChangeMap_comp (h'' : (b'.comp b).comp (algebraMap A B) =
      (algebraMap A'' B'').comp (a'.comp a)) :
    baseChangeMap (a'.comp a) (b'.comp b) h'' =
      (derivedExtendScalarsComp.{w, w', w''} b b').hom.app (CotangentComplex A B) ≫
        (derivedExtendScalars b').map (baseChangeMap a b h) ≫ baseChangeMap a' b' h' := by
  apply ((derivedExtendScalarsAdj (b'.comp b)).homEquiv _ _).injective
  rw [homEquiv_baseChangeMap, Adjunction.homEquiv_naturality_right,
    homEquiv_derivedExtendScalarsComp_hom_app, ← (derivedExtendScalarsCompAdj b b').homEquiv_unit,
    derivedExtendScalarsCompAdj_homEquiv_apply, Adjunction.homEquiv_naturality_left,
    homEquiv_baseChangeMap, Adjunction.homEquiv_naturality_right, homEquiv_baseChangeMap,
    Category.assoc]
  exact map_comp a b h a' b' h' h''

/-- A diagonal filler of the square makes the induced map zero. Indeed the square factors
through `B → B`, whose cotangent complex vanishes. -/
lemma map_eq_zero_of_lift (s : B →+* A') (hs : s.comp (algebraMap A B) = a)
    (hs' : (algebraMap A' B').comp s = b) : map a b h = 0 := by
  subst a
  have hz := ((ModuleCat.restrictScalars.{u} (RingHom.id B)).mapDerivedCategory.map_isZero
    (isZero_self B)).eq_of_tgt (map (algebraMap A B) (RingHom.id B) rfl) 0
  have e := map_comp (algebraMap A B) (RingHom.id B) rfl s b hs'.symm h
  rw [hz, Limits.zero_comp] at e
  exact e

/-- Base change along a square with a diagonal filler gives the zero comparison. -/
lemma baseChangeMap_eq_zero_of_lift (s : B →+* A') (hs : s.comp (algebraMap A B) = a)
    (hs' : (algebraMap A' B').comp s = b) : baseChangeMap a b h = 0 := by
  apply ((derivedExtendScalarsAdj b).homEquiv _ _).injective
  rw [homEquiv_baseChangeMap, map_eq_zero_of_lift a b h s hs hs', Adjunction.homEquiv_unit,
    Functor.map_zero, Limits.comp_zero]

end Algebra.CotangentComplex
