/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import TauCeti.Algebra.Homology.HomotopyCategory.NatTransShift

/-!
# Natural transformations of unbounded right derived functors

A natural transformation `α : F ⟶ G` of additive functors between abelian categories induces a
natural transformation `RF ⟶ RG` of the unbounded right derived functors
(`CategoryTheory.NatTrans.rightDerivedFunctor`). It is characterized by its compatibility with the
comparisons `F(K) ⟶ RF(K)` and `G(K) ⟶ RG(K)` on all complexes `K`
(`CategoryTheory.NatTrans.rightDerivedFunctor_fach`), it is functorial in `α`, and it commutes with
the shifts. On an object `X` placed in one degree it is compatible with `α_X`
(`CategoryTheory.NatTrans.rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctor_app`). For an
isomorphism of functors it is the isomorphism `CategoryTheory.NatIso.rightDerivedFunctor`. For
example, the restriction maps from sections over an open subset to sections over a smaller one
induce restriction maps of derived sections.

Mathlib's `CategoryTheory.NatTrans.rightDerivedFunctorPlus` is the analogous construction for
bounded below derived categories.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory TauCeti Functor

universe w w' v v' u u'

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- The natural transformation `RF ⟶ RG` of right derived functors induced by a natural
transformation `α : F ⟶ G` of additive functors. -/
def rightDerivedFunctor (α : F ⟶ G) : F.rightDerivedFunctor ⟶ G.rightDerivedFunctor :=
  rightDerivedNatTrans _ _ F.rightDerivedFunctorUnith G.rightDerivedFunctorUnith
    (HomotopyCategory.quasiIso C (.up ℤ))
    (whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh)

/-- The transformation `RF ⟶ RG` induced by `α : F ⟶ G` is compatible with the comparisons
`F(K) ⟶ RF(K)` and `G(K) ⟶ RG(K)`. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctor_fach (α : F ⟶ G) :
    F.rightDerivedFunctorUnith ≫ whiskerLeft Qh α.rightDerivedFunctor =
      whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh ≫ G.rightDerivedFunctorUnith :=
  rightDerivedNatTrans_fac _ _ _ _ _ _

/-- On a complex `K`, the transformation `RF ⟶ RG` induced by `α : F ⟶ G` is compatible with the
comparisons `F(K) ⟶ RF(K)` and `G(K) ⟶ RG(K)`. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctor_fach_app (α : F ⟶ G) (K : HomotopyCategory C (.up ℤ)) :
    F.rightDerivedFunctorUnith.app K ≫ α.rightDerivedFunctor.app (Qh.obj K) =
      Qh.map ((NatTrans.mapHomotopyCategory α (.up ℤ)).app K) ≫
        G.rightDerivedFunctorUnith.app K :=
  congr($(α.rightDerivedFunctor_fach).app K)

/-- The transformation `RF ⟶ RG` induced by a natural transformation `F ⟶ G` commutes with the
shifts. -/
instance rightDerivedFunctor_commShift (α : F ⟶ G) :
    NatTrans.CommShift α.rightDerivedFunctor ℤ :=
  .of_isRightDerivedFunctor F.rightDerivedFunctorUnith G.rightDerivedFunctorUnith
    (whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh)
    (HomotopyCategory.quasiIso C (.up ℤ)) α.rightDerivedFunctor_fach

variable (F) in
/-- The identity of `F` induces the identity of `RF`. -/
@[simp]
lemma rightDerivedFunctor_id : rightDerivedFunctor (𝟙 F) = 𝟙 F.rightDerivedFunctor :=
  rightDerived_ext _ F.rightDerivedFunctorUnith (HomotopyCategory.quasiIso C (.up ℤ)) _ _ _
    (by simp)

/-- The transformation of right derived functors induced by a composite is the composite of the
induced transformations. -/
@[reassoc]
lemma rightDerivedFunctor_comp (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).rightDerivedFunctor = α.rightDerivedFunctor ≫ β.rightDerivedFunctor :=
  rightDerived_ext _ F.rightDerivedFunctorUnith (HomotopyCategory.quasiIso C (.up ℤ)) _ _ _
    (by simp)

/-- On an object `X` placed in degree `n`, the transformation `RF ⟶ RG` induced by `α : F ⟶ G` is
compatible with `α` through the comparisons `F(X)[n] ⟶ RF(X[n])` and `G(X)[n] ⟶ RG(X[n])`. -/
@[reassoc]
lemma rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctor_app (α : F ⟶ G) (n : ℤ) (X : C) :
    (F.rightDerivedFunctorSingleUnit n).app X ≫
        α.rightDerivedFunctor.app ((singleFunctor C n).obj X) =
      (singleFunctor D n).map (α.app X) ≫ (G.rightDerivedFunctorSingleUnit n).app X := by
  -- on the complex `X[n]`, the transformation of functors on complexes induced by `α` is `α_X`
  have h := HomologicalComplex.natTransMapHomologicalComplex_app_single_obj α (.up ℤ) n X
  rw [← Iso.app_hom, ← Iso.inv_comp_eq] at h
  have h₀ : Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((F.mapCochainComplexSingleFunctor n).inv.app X)) ≫
      Qh.map ((NatTrans.mapHomotopyCategory α (.up ℤ)).app
        ((HomotopyCategory.quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C n).obj X))) =
      Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((CochainComplex.singleFunctor D n).map (α.app X))) ≫
      Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((G.mapCochainComplexSingleFunctor n).inv.app X)) := by
    -- `Functor.mapCochainComplexSingleFunctor` is `HomologicalComplex.singleMapHomologicalComplex`
    -- by definition
    have h' := (HomotopyCategory.quotient D (.up ℤ) ⋙ Qh).congr_map h
    simp only [Functor.map_comp, Functor.comp_map] at h'
    exact h'
  have h₁ := (quotientCompQhIso D).inv.naturality ((CochainComplex.singleFunctor D n).map (α.app X))
  have h₂ := (singleFunctorIsoCompQ D n).hom.naturality (α.app X)
  simp only [Functor.comp_map] at h₁ h₂
  simp only [rightDerivedFunctorSingleUnit_app, Category.assoc, α.rightDerivedFunctor.naturality]
  rw [rightDerivedFunctor_fach_app_assoc, reassoc_of% h₀, reassoc_of% h₂, reassoc_of% h₁]

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The isomorphism `RF ≅ RG` induced by an isomorphism `F ≅ G` is given by the natural
transformation `RF ⟶ RG` induced by `F ⟶ G`. -/
@[simp]
lemma rightDerivedFunctor_hom (e : F ≅ G) :
    (NatIso.rightDerivedFunctor e).hom = NatTrans.rightDerivedFunctor e.hom :=
  rightDerived_ext _ F.rightDerivedFunctorUnith (HomotopyCategory.quasiIso C (.up ℤ)) _ _ _ <| by
    ext K
    exact (NatIso.comp_rightDerivedFunctor_hom_app e K).trans
      (NatTrans.rightDerivedFunctor_fach_app e.hom K).symm

/-- The inverse of the isomorphism `RF ≅ RG` induced by an isomorphism `F ≅ G` is given by the
natural transformation `RG ⟶ RF` induced by the inverse `G ⟶ F`. -/
@[simp]
lemma rightDerivedFunctor_inv (e : F ≅ G) :
    (NatIso.rightDerivedFunctor e).inv = NatTrans.rightDerivedFunctor e.inv := by
  rw [← Category.comp_id (NatIso.rightDerivedFunctor e).inv, Iso.inv_comp_eq,
    rightDerivedFunctor_hom, ← NatTrans.rightDerivedFunctor_comp]
  simp

end CategoryTheory.NatIso
