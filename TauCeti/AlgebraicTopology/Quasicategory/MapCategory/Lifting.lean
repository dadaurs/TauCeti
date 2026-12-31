/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Lifting homotopies with prescribed class

A natural transformation between functors of quasicategories is given by a homotopy, which is
determined only up to homotopy. If its restriction along a monomorphism, or its composite with an
inner fibration, is represented by a given homotopy, then it can be represented by a homotopy which
strictly extends or lifts the given one. Moreover, a natural equivalence out of a restriction along
a monomorphism extends.

## Main results

* `SSet.MapCategory.exists_precomp_eq`: extension of homotopies along a monomorphism.
* `SSet.MapCategory.exists_postcomp_eq`: lifting of homotopies along an inner fibration.
* `SSet.MapCategory.exists_pre_map_eq`: extension of natural equivalences along a monomorphism.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet.MapCategory

open HomotopyCategory

variable {X Y Z W : SSet.{u}}

private lemma exists_homotopy_of_innerFibration (Ξ : (ihom X).obj Y ⟶ (ihom Z).obj W)
    [InnerFibration Ξ] [Quasicategory Y] [Quasicategory W] {f g : X ⟶ Y} {f' g' : Z ⟶ W}
    (hf : Ξ.app _ ((ihomObj₀Equiv _ _).symm f) = (ihomObj₀Equiv _ _).symm f')
    (hg : Ξ.app _ ((ihomObj₀Equiv _ _).symm g) = (ihomObj₀Equiv _ _).symm g')
    (J : Homotopy f g) (J' H : Homotopy f' g') (hJ : curry J.h ≫ Ξ = curry J'.h)
    (h : cls J' = cls H) : ∃ L : Homotopy f g, cls L = cls J ∧ curry L.h ≫ Ξ = curry H.h := by
  have h₀ : (((ihomEdgeEquiv _ _).symm J).map Ξ) = ((ihomEdgeEquiv _ _).symm J').ofEq hf.symm
      hg.symm := Edge.ext (by
    refine Eq.trans ?_ (Edge.ofEq_edge _ hf.symm hg.symm).symm
    rw [Edge.map_edge, ihomEdgeEquiv_symm_apply_edge,
      ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp, hJ])
  obtain ⟨e, he, he'⟩ := InnerFibration.exists_map_eq_and_homMk_eq Ξ ((ihomEdgeEquiv _ _).symm J)
    (((ihomEdgeEquiv _ _).symm H).ofEq hf.symm hg.symm)
    ((congrArg homMk h₀).trans (homMk_ofEq_congr (cls_eq_iff.1 h) _ _))
  obtain ⟨L, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective e
  refine ⟨L, cls_eq_iff.2 he', yonedaEquiv.injective ?_⟩
  have := (congrArg Edge.edge he).trans (Edge.ofEq_edge _ hf.symm hg.symm)
  rwa [Edge.map_edge, ihomEdgeEquiv_symm_apply_edge,
    ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp] at this

/-- **Extension of homotopies.** Let `i` be a monomorphism and `φ` a natural transformation of
functors to a quasicategory. If the restriction of `φ` along `i` is represented by a homotopy `H`,
then `φ` is represented by a homotopy which extends `H`. -/
theorem exists_precomp_eq [Quasicategory Y] (i : Z ⟶ X) [Mono i] {f g : X ⟶ Y} (φ : of f ⟶ of g)
    (H : Homotopy (i ≫ f) (i ≫ g)) (h : (pre i Y).map φ = cls H) :
    ∃ L : Homotopy f g, cls L = φ ∧ i ▷ _ ≫ L.h = H.h := by
  obtain ⟨J, rfl⟩ := cls_surjective φ
  rw [pre_map_cls] at h
  obtain ⟨L, hL, hL'⟩ := exists_homotopy_of_innerFibration ((MonoidalClosed.pre i).app Y)
    (pre_app_app_ihomObj₀Equiv_symm i f) (pre_app_app_ihomObj₀Equiv_symm i g) J (J.precomp i) H
    (by rw [curry_pre_app, Homotopy.precomp_h]) h
  exact ⟨L, hL, curry_injective (by rw [← hL', curry_pre_app])⟩

/-- **Lifting of homotopies.** Let `p` be an inner fibration of quasicategories and `φ` a natural
transformation of functors to its source. If the composite of `φ` with `p` is represented by a
homotopy `H`, then `φ` is represented by a homotopy which lifts `H`. -/
theorem exists_postcomp_eq [Quasicategory Y] [Quasicategory W] (p : Y ⟶ W) [InnerFibration p]
    {f g : X ⟶ Y} (φ : of f ⟶ of g) (H : Homotopy (f ≫ p) (g ≫ p))
    (h : (post X p).map φ = cls H) : ∃ L : Homotopy f g, cls L = φ ∧ L.h ≫ p = H.h := by
  obtain ⟨J, rfl⟩ := cls_surjective φ
  rw [post_map_cls] at h
  have key (f : X ⟶ Y) : ((ihom X).map p).app _ ((ihomObj₀Equiv _ _).symm f) =
      (ihomObj₀Equiv _ _).symm (f ≫ p) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
  obtain ⟨L, hL, hL'⟩ := exists_homotopy_of_innerFibration ((ihom X).map p) (key f) (key g) J
    (J.postcomp p) H (by rw [← curry_natural_right, Homotopy.postcomp_h]) h
  exact ⟨L, hL, curry_injective (by rw [← hL', ← curry_natural_right])⟩

/-- **Extension of natural equivalences.** Let `i` be a monomorphism and `f` a functor to a
quasicategory. A natural equivalence from the restriction of `f` along `i` to `g` is the restriction
of a natural equivalence from `f` to an extension of `g`. -/
theorem exists_pre_map_eq [Quasicategory Y] (i : Z ⟶ X) [Mono i] {f : X ⟶ Y} {g : Z ⟶ Y}
    (β : of (i ≫ f) ≅ of g) : ∃ (g' : X ⟶ Y) (h : i ≫ g' = g) (γ : of f ≅ of g'),
      (pre i Y).map γ.hom ≫ eqToHom (congrArg of h) = β.hom := by
  obtain ⟨H, hH⟩ := cls_surjective β.hom
  have hH' : IsIso (cls H).hom := by
    have : IsIso (cls H) := hH ▸ inferInstance
    exact inferInstanceAs (IsIso ((inducedFunctor _).map (cls H)))
  have hf := pre_app_app_ihomObj₀Equiv_symm i f
  obtain ⟨y, e, he, hy⟩ := CategoricalFibration.exists_isEquivalence_lift
    (p := (MonoidalClosed.pre i).app Y) ((ihomObj₀Equiv _ _).symm f)
    (((ihomEdgeEquiv _ _).symm H).ofEq hf.symm rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
      (cls_hom H ▸ hH')))
  replace hy := hy.trans (Edge.ofEq_edge _ hf.symm rfl)
  obtain ⟨g', rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective y
  obtain rfl : i ≫ g' = g := by
    apply (ihomObj₀Equiv _ _).symm.injective
    rw [← pre_app_app_ihomObj₀Equiv_symm, ← (e.map ((MonoidalClosed.pre i).app Y)).tgt_eq,
      Edge.map_edge, hy, Edge.tgt_eq]
  obtain ⟨L, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective e
  have hL : IsIso (cls L) := by
    have : IsIso ((inducedFunctor _).map (cls L)) :=
      (congrArg (IsIso (C := HomotopyCategory _)) (cls_hom L)).mpr
        ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 he)
    exact isIso_of_reflects_iso (cls L) (inducedFunctor _)
  refine ⟨g', rfl, asIso (cls L), ?_⟩
  refine (Category.comp_id ((pre i Y).map (cls L))).trans ?_
  rw [pre_map_cls, ← hH]
  refine cls_congr (curry_injective ?_)
  rw [Homotopy.precomp_h, ← curry_pre_app]
  apply yonedaEquiv.injective
  rwa [ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp] at hy

end SSet.MapCategory

end
