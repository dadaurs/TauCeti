/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Acyclic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic

import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.NatTrans

/-!
# The right derived functor of a composite on objects

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with K-injective
replacements, such that `F` sends K-injective complexes to K-injective complexes. This file studies
the isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` on an object `X` of `C` placed in one degree.

Let `e : F ⋙ G ≅ H` be an isomorphism of functors. The edge map
`RG(F(X)[n]) ⟶ RH(X[n])` (`CategoryTheory.Functor.rightDerivedFunctorSingleEdge`) is compatible with
the comparisons `G(F(X))[n] ⟶ RG(F(X)[n])` and `H(X)[n] ⟶ RH(X[n])`.

Suppose that `X` is acyclic for `F`, in the sense that the comparison `F(X)[n] ⟶ RF(X[n])` is an
isomorphism. Then the edge map at `X` is an isomorphism, and the comparison for `G` at `F(X)` is an
isomorphism if and only if the comparison for `H` at `X` is one
(`CategoryTheory.Functor.isIso_rightDerivedFunctorSingleUnit_app_obj_iff`). If `F` is exact, every
object is acyclic for `F`.

The functor `H` is part of the data because a composite often has a simpler description. For
example, let `F` be the direct image `u_*` of sheaves along a functor of sites and `G` the sections
over `V`. Then `H` is the functor of sections over `u(V)`.

For complexes in place of objects, the edge map is
`CategoryTheory.Functor.rightDerivedFunctorEdgeh`.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732), for the
  edge map of the Leray spectral sequence.
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti

universe w w' w'' v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  [HasKInjectiveResolutions D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  (hF : ∀ I : CochainComplex C ℤ, I.IsKInjective →
    CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))

omit [HasDerivedCategory.{w} C] [HasKInjectiveResolutions C] [HasDerivedCategory.{w'} D]
  [HasKInjectiveResolutions D] [HasDerivedCategory.{w''} E] in
/-- For an object `X` placed in degree `n`, the identification `(F ⋙ G)(X)[n] ≅ G(F(X[n]))` is the
composite of the identifications for `G` and for `F`. -/
private lemma mapHomotopyCategoryCompIso_inv_app_single (n : ℤ) (X : C) :
    (HomotopyCategory.quotient E (.up ℤ)).map
        (((F ⋙ G).mapCochainComplexSingleFunctor n).inv.app X) ≫
      (F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app
        ((HomotopyCategory.quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C n).obj X)) =
    (HomotopyCategory.quotient E (.up ℤ)).map
        ((G.mapCochainComplexSingleFunctor n).inv.app (F.obj X)) ≫
      (G.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((F.mapCochainComplexSingleFunctor n).inv.app X)) := by
  have h : (HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) (.up ℤ) n).inv.app X ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app _ =
      (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) n).inv.app (F.obj X) ≫
        (G.mapHomologicalComplex (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).inv.app X) := by
    rw [HomologicalComplex.singleMapHomologicalComplex_comp_inv_app]
    ext i
    simp
  exact (HomotopyCategory.quotient E (.up ℤ)).congr_map h

/-- On an object `X` placed in degree `n`, the isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` is compatible with
the comparisons: the comparison for `F ⋙ G` followed by it is the comparison for `G` at `F(X)`
followed by `RG` applied to the comparison for `F`. -/
lemma rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctorCompIso_hom_app (n : ℤ) (X : C) :
    ((F ⋙ G).rightDerivedFunctorSingleUnit n).app X ≫
        (F.rightDerivedFunctorCompIso G hF).hom.app ((singleFunctor C n).obj X) =
      (G.rightDerivedFunctorSingleUnit n).app (F.obj X) ≫
        G.rightDerivedFunctor.map ((F.rightDerivedFunctorSingleUnit n).app X) := by
  have h := Qh.congr_map (F.mapHomotopyCategoryCompIso_inv_app_single G n X)
  have h' := G.rightDerivedFunctorUnith.naturality ((HomotopyCategory.quotient D (.up ℤ)).map
    ((F.mapCochainComplexSingleFunctor n).inv.app X))
  simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj] at h h'
  simp only [rightDerivedFunctorSingleUnit_app, Category.assoc, NatTrans.naturality]
  rw [comp_rightDerivedFunctorCompIso_hom_app_assoc, reassoc_of% h]
  simp only [mapHomotopyCategory_obj_quotient_obj]
  rw [reassoc_of% h']
  simp only [← Functor.map_comp, Category.assoc, Functor.comp_map, Functor.comp_obj,
    Iso.inv_hom_id_app_assoc]
  rw [Iso.hom_inv_id_app_assoc]

section Edge

variable {G}
variable {H : C ⥤ E} [H.Additive] (e : F ⋙ G ≅ H)

/-- The edge map `RG(F(X)[n]) ⟶ RH(X[n])`, natural in the object `X`, for an isomorphism
`e : F ⋙ G ≅ H`. It is the image under `RG` of the comparison `F(X)[n] ⟶ RF(X[n])`, followed by the
isomorphisms `RF ⋙ RG ≅ R(F ⋙ G) ≅ RH`. -/
noncomputable def rightDerivedFunctorSingleEdge (n : ℤ) :
    F ⋙ singleFunctor D n ⋙ G.rightDerivedFunctor ⟶ singleFunctor C n ⋙ H.rightDerivedFunctor :=
  whiskerRight (F.rightDerivedFunctorSingleUnit n) G.rightDerivedFunctor ≫
    whiskerLeft (singleFunctor C n)
      ((F.rightDerivedFunctorCompIso G hF).inv ≫ (NatIso.rightDerivedFunctor e).hom)

/-- The edge map on an object `X`. -/
lemma rightDerivedFunctorSingleEdge_app (n : ℤ) (X : C) :
    (F.rightDerivedFunctorSingleEdge hF e n).app X =
      G.rightDerivedFunctor.map ((F.rightDerivedFunctorSingleUnit n).app X) ≫
        (F.rightDerivedFunctorCompIso G hF).inv.app ((singleFunctor C n).obj X) ≫
          (NatIso.rightDerivedFunctor e).hom.app ((singleFunctor C n).obj X) := by
  simp [rightDerivedFunctorSingleEdge]

/-- The comparison `G(F(X))[n] ⟶ RG(F(X)[n])` followed by the edge map is the isomorphism
`G(F(X)) ≅ H(X)` followed by the comparison `H(X)[n] ⟶ RH(X[n])`. -/
theorem rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctorSingleEdge_app (n : ℤ) (X : C) :
    (G.rightDerivedFunctorSingleUnit n).app (F.obj X) ≫
        (F.rightDerivedFunctorSingleEdge hF e n).app X =
      (singleFunctor E n).map (e.hom.app X) ≫ (H.rightDerivedFunctorSingleUnit n).app X := by
  rw [rightDerivedFunctorSingleEdge_app, ← Category.assoc,
    ← F.rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctorCompIso_hom_app G hF,
    Category.assoc, Iso.hom_inv_id_app_assoc, NatIso.rightDerivedFunctor_hom,
    NatTrans.rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctor_app]

/-- The compatibility of the edge map with the comparisons for `G` and `H`, as an equality of
natural transformations. -/
theorem whiskerLeft_rightDerivedFunctorSingleUnit_comp_rightDerivedFunctorSingleEdge (n : ℤ) :
    whiskerLeft F (G.rightDerivedFunctorSingleUnit n) ≫ F.rightDerivedFunctorSingleEdge hF e n =
      (associator F G (singleFunctor E n)).inv ≫ whiskerRight e.hom (singleFunctor E n) ≫
        H.rightDerivedFunctorSingleUnit n := by
  ext X
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app]
  rw [rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctorSingleEdge_app]
  exact (Category.id_comp _).symm

/-- If the comparison `F(X)[n] ⟶ RF(X[n])` is an isomorphism, then so is the edge map
`RG(F(X)[n]) ⟶ RH(X[n])`. -/
instance isIso_rightDerivedFunctorSingleEdge_app (n : ℤ) (X : C)
    [IsIso ((F.rightDerivedFunctorSingleUnit n).app X)] :
    IsIso ((F.rightDerivedFunctorSingleEdge hF e n).app X) := by
  rw [rightDerivedFunctorSingleEdge_app]
  infer_instance

/-- If `F` is exact, the edge map `RG(F(X)[n]) ⟶ RH(X[n])` is an isomorphism for all `X`. -/
instance isIso_rightDerivedFunctorSingleEdge [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) : IsIso (F.rightDerivedFunctorSingleEdge hF e n) :=
  NatIso.isIso_of_isIso_app _

include hF e in
/-- Let `e : F ⋙ G ≅ H`, and let `X` be an object for which the comparison `F(X)[n] ⟶ RF(X[n])` is
an isomorphism, for instance any object if `F` is exact. Then the comparison
`G(F(X))[n] ⟶ RG(F(X)[n])` is an isomorphism if and only if the comparison `H(X)[n] ⟶ RH(X[n])` is
one. -/
theorem isIso_rightDerivedFunctorSingleUnit_app_obj_iff (n : ℤ) (X : C)
    [IsIso ((F.rightDerivedFunctorSingleUnit n).app X)] :
    IsIso ((G.rightDerivedFunctorSingleUnit n).app (F.obj X)) ↔
      IsIso ((H.rightDerivedFunctorSingleUnit n).app X) := by
  rw [← isIso_comp_right_iff _ ((F.rightDerivedFunctorSingleEdge hF e n).app X),
    rightDerivedFunctorSingleUnit_app_comp_rightDerivedFunctorSingleEdge_app, isIso_comp_left_iff]

end Edge

end CategoryTheory.Functor
