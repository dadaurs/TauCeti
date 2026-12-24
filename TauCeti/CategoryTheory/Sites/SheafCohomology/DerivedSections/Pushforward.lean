/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Acyclic
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.SheafCohomology.DerivedSections.Basic

import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Single

/-!
# Derived sections of a direct image

Let `u : C ⥤ D` be a continuous functor from a site `(C, J)` to a site `(D, K)`, and let `u_*` be
the direct image `F ↦ F(u(-))` from sheaves on `D` to sheaves on `C`. The sections of `u_* F` over
an object `V` of `C` are the sections of `F` over `u(V)`
(`CategoryTheory.Functor.sheafSectionsPushforwardIso`).

Suppose that `u_*` has an exact left adjoint on abelian sheaves. This file constructs the map
`RΓ(V, u_* F) ⟶ RΓ(u(V), F)` on derived sections, natural in the abelian sheaf `F`
(`CategoryTheory.Adjunction.derivedSectionsPushforward`). It is compatible with the identification
of sections.

Suppose that the comparison `(u_* F)[0] ⟶ Ru_*(F[0])` is an isomorphism, that is, the higher direct
images of `F` vanish. Then the map is an isomorphism for `F`, and `F(u(V))[0] ⟶ RΓ(u(V), F)` is an
isomorphism if and only if `(u_* F)(V)[0] ⟶ RΓ(V, u_* F)` is one. The condition holds for all `F` if
`u_*` is exact, for instance if it is an equivalence of categories.

For the cohomology groups in place of derived sections, see
`CategoryTheory.Functor.extUliftFreeYonedaSheafPushforward`.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732), for the
  edge map of the Leray spectral sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite DerivedCategory TauCeti.CategoryTheory

universe w w₁ w₂ w₃ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace CategoryTheory.Functor

/-- The sections over `V` of the direct image `u_* F = F(u(-))` of a sheaf `F` are the sections of
`F` over `u(V)`. The components of the isomorphism are identities. -/
def sheafSectionsPushforwardIso (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] (A : Type*) [Category* A] (V : C) :
    u.sheafPushforwardContinuous A J K ⋙ (sheafSections J A).obj (op V) ≅
      (sheafSections K A).obj (op (u.obj V)) :=
  Iso.refl _

/-- The components of `sheafSectionsPushforwardIso` are identities. -/
@[simp]
lemma sheafSectionsPushforwardIso_hom_app (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] (A : Type*) [Category* A] (V : C)
    (F : Sheaf K A) :
    (u.sheafSectionsPushforwardIso J K A V).hom.app F = 𝟙 (F.obj.obj (op (u.obj V))) :=
  (rfl)

/-- The components of the inverse of `sheafSectionsPushforwardIso` are identities. -/
@[simp]
lemma sheafSectionsPushforwardIso_inv_app (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] (A : Type*) [Category* A] (V : C)
    (F : Sheaf K A) :
    (u.sheafSectionsPushforwardIso J K A V).inv.app F = 𝟙 (F.obj.obj (op (u.obj V))) :=
  (rfl)

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {u : C ⥤ D} {J : GrothendieckTopology C} {K : GrothendieckTopology D} [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasDerivedCategory.{w₁} (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₂} (Sheaf K AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₃} AddCommGrpCat.{w}]
  [TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{w})]
  {L : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}} [PreservesFiniteLimits L]
  (adj : L ⊣ u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)

/-- The map `RΓ(V, u_* F) ⟶ RΓ(u(V), F)`, natural in the abelian sheaf `F`, for a functor of sites
`u` whose direct image `u_*` has an exact left adjoint. It is the edge map of the Leray spectral
sequence. -/
def derivedSectionsPushforward (V : C) :
    u.sheafPushforwardContinuous AddCommGrpCat.{w} J K ⋙ singleFunctor _ 0 ⋙ J.derivedSections V ⟶
      singleFunctor _ 0 ⋙ K.derivedSections (u.obj V) :=
  (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).rightDerivedFunctorSingleEdge
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I)
    (u.sheafSectionsPushforwardIso J K AddCommGrpCat.{w} V) 0

/-- The map `RΓ(V, u_* F) ⟶ RΓ(u(V), F)` is compatible with the identification of the sections of
`u_* F` over `V` with those of `F` over `u(V)`. -/
lemma whiskerLeft_rightDerivedFunctorSingleUnit_comp_derivedSectionsPushforward (V : C) :
    Functor.whiskerLeft (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
          (((sheafSections J AddCommGrpCat.{w}).obj (.op V)).rightDerivedFunctorSingleUnit 0) ≫
        derivedSectionsPushforward adj V =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (u.sheafSectionsPushforwardIso J K AddCommGrpCat.{w} V).hom
          (singleFunctor AddCommGrpCat.{w} 0) ≫
        ((sheafSections K AddCommGrpCat.{w}).obj (.op (u.obj V))).rightDerivedFunctorSingleUnit 0 :=
  Functor.whiskerLeft_rightDerivedFunctorSingleUnit_comp_rightDerivedFunctorSingleEdge _ _ _ _

/-- If `u_*` has an exact left adjoint and the comparison `(u_* F)[0] ⟶ Ru_*(F[0])` is an
isomorphism, then the map `RΓ(V, u_* F) ⟶ RΓ(u(V), F)` is an isomorphism. -/
instance isIso_derivedSectionsPushforward_app (V : C) (F : Sheaf K AddCommGrpCat.{w})
    [IsIso (((u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).rightDerivedFunctorSingleUnit
      0).app F)] :
    IsIso ((derivedSectionsPushforward adj V).app F) :=
  Functor.isIso_rightDerivedFunctorSingleEdge_app _ _ _ _ _

/-- If the direct image `u_*` is exact and has an exact left adjoint, then the map
`RΓ(V, u_* F) ⟶ RΓ(u(V), F)` is an isomorphism for all `F`. -/
instance isIso_derivedSectionsPushforward
    [PreservesFiniteColimits (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)] (V : C) :
    IsIso (derivedSectionsPushforward adj V) :=
  Functor.isIso_rightDerivedFunctorSingleEdge _ _ _ _

include adj in
/-- Suppose that the direct image `u_*` has an exact left adjoint, and let `F` be an abelian sheaf
for which the comparison `(u_* F)[0] ⟶ Ru_*(F[0])` is an isomorphism, for instance any abelian sheaf
if `u_*` is exact. Then `(u_* F)(V)[0] ⟶ RΓ(V, u_* F)` is an isomorphism if and only if
`F(u(V))[0] ⟶ RΓ(u(V), F)` is one. -/
theorem isIso_rightDerivedFunctorSingleUnit_sheafPushforwardContinuous_iff (V : C)
    (F : Sheaf K AddCommGrpCat.{w})
    [IsIso (((u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).rightDerivedFunctorSingleUnit
      0).app F)] :
    IsIso ((((sheafSections J AddCommGrpCat.{w}).obj (.op V)).rightDerivedFunctorSingleUnit 0).app
        ((u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).obj F)) ↔
      IsIso ((((sheafSections K AddCommGrpCat.{w}).obj
        (.op (u.obj V))).rightDerivedFunctorSingleUnit 0).app F) :=
  Functor.isIso_rightDerivedFunctorSingleUnit_app_obj_iff _
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I)
    (u.sheafSectionsPushforwardIso J K AddCommGrpCat.{w} V) 0 F

end CategoryTheory.Adjunction
