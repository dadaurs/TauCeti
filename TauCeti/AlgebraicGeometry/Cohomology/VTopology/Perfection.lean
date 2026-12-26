/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.VTopology.Derived
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfection
public import TauCeti.CategoryTheory.Sites.SheafCohomology.DerivedSections.Pushforward

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.AffineHom
import TauCeti.CategoryTheory.Sites.DenseSubsite.Comp

/-!
# v-cohomology of vector bundles on the site of all quasi-compact quasi-separated schemes

Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`, not necessarily perfect, and `E` a
finite locally free module on its perfection. On the site of all quasi-compact quasi-separated
schemes `T` over `X` with the v-topology, `E` defines the presheaf

`T ↦ Γ(T^perf, E|_{T^perf})`.

This file proves that it is a v-sheaf with the same cohomology as `E` on the site of perfect
schemes.

The perfection of `X` is given by a perfect scheme `Y` and an isomorphism `c : X^perf ⟶ Y`, and `E`
is a module on `Y`. There are two main cases.

* For any `X`, one may take `Y = X^perf` and the identity `c`.
* If `X` is perfect, one may take `Y = X` and the structure morphism `c : X^perf ⟶ X`, which is
  `AlgebraicGeometry.PerfectQCQSScheme.uliftPerfectionIso`. Then `E` is a module on `X` itself, and
  the results compare the site of all schemes over `X` with the site of perfect schemes over `X`.

The presheaf above is the composite of the v-sheaf attached to `E` on perfect schemes over `Y`
(`AlgebraicGeometry.PerfectQCQSScheme.bundleSheaf`) with the functor `T ↦ T^perf`, which is a dense
subsite (`AlgebraicGeometry.QCQSCharPScheme.isDenseSubsite_overPerfection`). So it is a sheaf
(`AlgebraicGeometry.QCQSCharPScheme.perfectionBundleSheaf`), and the following hold.

* The derived sections agree: `RΓ_v(T, E) ≅ RΓ_v(T^perf, E)`, with the site of all schemes over `X`
  on the left and the site of perfect schemes over `Y` on the right
  (`AlgebraicGeometry.QCQSCharPScheme.derivedSectionsPerfectionIso`). The isomorphism is compatible
  with the comparisons of sections with derived sections, and with the natural maps from
  `Γ(Y, E)[0]`.
* If `X` is affine, the natural map `Γ(Y, E)[0] ⟶ RΓ_v(X, E)` is an isomorphism
  (`AlgebraicGeometry.QCQSCharPScheme.isIso_globalSectionsToDerivedSections`).
* In particular, let `A` be a perfect ring and `M` a finite projective `A`-module. Then the natural
  map `M[0] ⟶ RΓ_v(Spec A, M~)` is an isomorphism also for the site of all quasi-compact
  quasi-separated schemes over `Spec A`
  (`AlgebraicGeometry.QCQSCharPScheme.isIso_moduleToDerivedSections`).
* The higher cohomology of `E` vanishes on every affine scheme over `X`
  (`AlgebraicGeometry.QCQSCharPScheme.subsingleton_H'_succ_perfectionBundleSheaf`).

The derived sections are objects of the derived category of abelian groups, with the groups lifted
to `Type (u + 1)`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), for Witt vectors of length one, and Proposition 4.5, which transfers
  the sheaf property from perfect schemes to all schemes over `𝔽_p`.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory TauCeti.AlgebraicGeometry

universe w₁ w₂ w₃ u

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime] {X : ULiftHom.{u + 1} (QCQSCharPScheme.{u} p)}
  {Y : ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p)}
  (c : (uliftToPerfectQCQSScheme.{u + 1} p).obj X ⟶ Y)

/-! ### The coefficient sheaf -/

/-- For a morphism `c : X^perf ⟶ Y`, the functor `(T ⟶ X) ↦ (T^perf ⟶ X^perf ⟶ Y)` from
quasi-compact quasi-separated schemes over `X` to perfect ones over `Y`, for the categories with
lifted morphisms. -/
noncomputable abbrev overPerfection : Over X ⥤ Over Y :=
  Over.post (X := X) (uliftToPerfectQCQSScheme.{u + 1} p) ⋙ Over.map c

/-- If `c : X^perf ⟶ Y` is an isomorphism, then perfection exhibits the site of quasi-compact
quasi-separated schemes over `X` as a dense subsite of the site of perfect schemes over `Y`. -/
instance isDenseSubsite_overPerfection [IsIso c] :
    (overPerfection c).IsDenseSubsite ((vTopology p).uliftHom.over X)
      ((PerfectQCQSScheme.vTopology p).uliftHom.over Y) :=
  let K := (PerfectQCQSScheme.vTopology p).uliftHom.{u + 1}
  let e := Over.mapIso (asIso c)
  have : e.functor.IsCocontinuous (K.over _) (K.over Y) :=
    inferInstanceAs ((Over.map c).IsCocontinuous (K.over _) (K.over Y))
  have : e.inverse.IsCocontinuous (K.over Y) (K.over _) :=
    inferInstanceAs ((Over.map (inv c)).IsCocontinuous (K.over Y) (K.over _))
  have : (Over.map c).IsDenseSubsite (K.over _) (K.over Y) :=
    e.isDenseSubsite_functor_of_isCocontinuous _ _
  Functor.isDenseSubsite_comp _ _ _ (K.over _) _

/-- For a morphism `c : X^perf ⟶ Y`, the functor which sends an abelian v-sheaf `F` on perfect
schemes over `Y` to the v-sheaf `T ↦ F(T^perf)` on quasi-compact quasi-separated schemes over `X`.
It is an equivalence of categories if `c` is an isomorphism. -/
noncomputable abbrev sheafRestrictPerfection :
    Sheaf ((PerfectQCQSScheme.vTopology p).uliftHom.over Y) AddCommGrpCat.{u + 1} ⥤
      Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1} :=
  (overPerfection c).sheafPushforwardContinuous _ _ _

/-- For a morphism `c : X^perf ⟶ Y` and a finite locally free module `E` on the perfect scheme `Y`,
the v-sheaf `T ↦ Γ(T^perf, E|_{T^perf})` on quasi-compact quasi-separated schemes over `X`. It is
the v-sheaf attached to `E` on perfect schemes over `Y`, composed with the perfection functor. The
values are lifted to `Type (u + 1)`. -/
noncomputable abbrev perfectionBundleSheaf :
    FiniteLocallyFreeSheaf (ULiftHom.down.obj Y).obj ⥤
      Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1} :=
  PerfectQCQSScheme.bundleSheaf Y ⋙ sheafRestrictPerfection c

/-- For an object `T ⟶ X` of the slice over `X`, the map from the global sections of a finite
locally free module `E` on `Y` to the sections over `T` of the v-sheaf attached to `E`, natural in
`E`: the pullback of sections along `T^perf ⟶ X^perf ⟶ Y`, lifted to `Type (u + 1)`. -/
noncomputable def globalSectionsToSheafSections (T : Over X) :
    (ObjectProperty.ι _ ⋙ Scheme.Modules.toPresheaf _ ⋙ (evaluation _ _).obj (op ⊤)) ⋙
        AddCommGrpCat.uliftFunctor.{u + 1} ⟶
      perfectionBundleSheaf c ⋙ (sheafSections _ _).obj (op T) :=
  TauCeti.AlgebraicGeometry.globalSectionsToSheafSections.{u + 1} (Scheme.isPerfectQCQS p).ι
      (PerfectQCQSScheme.vTopology p) Y ((overPerfection c).obj T) ≫
    Functor.whiskerLeft _ ((overPerfection c).sheafSectionsPushforwardIso _ _ _ T).inv ≫
      (Functor.associator _ _ _).inv

/-- By construction, `globalSectionsToSheafSections` is the map with the same name for the site of
perfect schemes over `Y`. -/
private lemma globalSectionsToSheafSections_app (T : Over X)
    (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj Y).obj) :
    (globalSectionsToSheafSections c T).app E =
      (TauCeti.AlgebraicGeometry.globalSectionsToSheafSections.{u + 1} (Scheme.isPerfectQCQS p).ι
        (PerfectQCQSScheme.vTopology p) Y ((overPerfection c).obj T)).app E ≫
          ((overPerfection c).sheafSectionsPushforwardIso ((vTopology p).uliftHom.over X)
            ((PerfectQCQSScheme.vTopology p).uliftHom.over Y) _ T).inv.app
              ((PerfectQCQSScheme.bundleSheaf Y).obj E) :=
  _ ≫= Category.comp_id _

/-- The map `globalSectionsToSheafSections` is the pullback of sections along the composite
`T^perf ⟶ X^perf ⟶ Y`. -/
lemma globalSectionsToSheafSections_app_apply (T : Over X)
    (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj Y).obj) (s : Γ(E.obj, ⊤)) :
    dsimp% (globalSectionsToSheafSections c T).app E (ULift.up s) =
      ULift.up ((ULiftHom.down.map ((overPerfection c).obj T).hom).hom.pullbackSections
        E.obj ⊤ s) := by
  rw [globalSectionsToSheafSections_app, Functor.sheafSectionsPushforwardIso_inv_app]
  exact TauCeti.AlgebraicGeometry.globalSectionsToSheafSections_app_apply
    (Scheme.isPerfectQCQS p).ι (PerfectQCQSScheme.vTopology p) Y ((overPerfection c).obj T) E s

/-! ### Affine schemes -/

/-- The perfection of an affine scheme is affine. -/
private lemma isAffine_uliftToPerfectQCQSScheme_obj (X : ULiftHom.{u + 1} (QCQSCharPScheme.{u} p))
    [IsAffine (ULiftHom.down.obj X).obj] :
    IsAffine (ULiftHom.down.obj ((uliftToPerfectQCQSScheme.{u + 1} p).obj X)).obj :=
  (Scheme.isAffine_perfection_iff _ p (ULiftHom.down.obj X).natCast_eq_zero).mpr ‹_›

variable [HasDerivedCategory.{w₁} (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})]
  [HasDerivedCategory.{w₃} AddCommGrpCat.{u + 1}]

/-- Let `c : X^perf ⟶ Y` be an isomorphism, `E` a finite locally free module on `Y`, and `T` an
affine scheme over `X`. Then the comparison of the sections over `T` of the v-sheaf attached to `E`
with its derived sections over `T` is an isomorphism. -/
theorem isIso_rightDerivedFunctorSingleUnit_perfectionBundleSheaf [IsIso c]
    (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj Y).obj) (T : Over X)
    [IsAffine (ULiftHom.down.obj T.left).obj] :
    IsIso ((((sheafSections ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1}).obj
      (op T)).rightDerivedFunctorSingleUnit 0).app ((perfectionBundleSheaf c).obj E)) := by
  let := HasDerivedCategory.standard
    (Sheaf ((PerfectQCQSScheme.vTopology p).uliftHom.over Y) AddCommGrpCat.{u + 1})
  have : IsAffine (ULiftHom.down.obj ((overPerfection c).obj T).left).obj :=
    isAffine_uliftToPerfectQCQSScheme_obj T.left
  exact ((sheafRestrictPerfection c).asEquivalence.symm.toAdjunction
    |>.isIso_rightDerivedFunctorSingleUnit_sheafPushforwardContinuous_iff T _).mpr
      (PerfectQCQSScheme.isIso_rightDerivedFunctorSingleUnit_bundleSheaf E
        ((overPerfection c).obj T))

omit [HasDerivedCategory.{w₁} (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})]
  [HasDerivedCategory.{w₃} AddCommGrpCat.{u + 1}] in
/-- **Vanishing of v-cohomology on affine schemes.** Let `c : X^perf ⟶ Y` be an isomorphism, `E` a
finite locally free module on `Y`, and `T` an affine scheme over `X`. Then the cohomology on `T` of
the v-sheaf attached to `E` vanishes in positive degrees. -/
theorem subsingleton_H'_succ_perfectionBundleSheaf [IsIso c]
    [HasExt.{u + 1} (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})]
    (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj Y).obj) (n : ℕ) (T : Over X)
    [IsAffine (ULiftHom.down.obj T.left).obj] :
    Subsingleton (((perfectionBundleSheaf c).obj E).H' (n + 1) T) := by
  let := HasDerivedCategory.standard
    (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})
  let := HasDerivedCategory.standard AddCommGrpCat.{u + 1}
  exact (GrothendieckTopology.isIso_rightDerivedFunctorSingleUnit_sheafSections_iff
    ((vTopology p).uliftHom.over X) _ _).mp
      (isIso_rightDerivedFunctorSingleUnit_perfectionBundleSheaf c E T) n

/-! ### Derived sections and the comparison of the two sites -/

/-- For `c : X^perf ⟶ Y` and `T ⟶ X`, the natural map `Γ(Y, E)[0] ⟶ RΓ_v(T, E)` from the global
sections of a finite locally free module `E` on `Y` to the derived sections over `T` of the v-sheaf
attached to `E`. It is the pullback of sections along `T^perf ⟶ X^perf ⟶ Y`, followed by the
comparison of sections with derived sections. -/
noncomputable def globalSectionsToDerivedSections (T : Over X) :
    ((ObjectProperty.ι _ ⋙ Scheme.Modules.toPresheaf _ ⋙ (evaluation _ _).obj (op ⊤)) ⋙
        AddCommGrpCat.uliftFunctor.{u + 1}) ⋙ singleFunctor _ 0 ⟶
      perfectionBundleSheaf c ⋙ singleFunctor _ 0 ⋙
        ((vTopology p).uliftHom.over X).derivedSections.{u + 1} T :=
  Functor.whiskerRight (globalSectionsToSheafSections c T) _ ≫
    Functor.whiskerLeft (perfectionBundleSheaf c)
      (((sheafSections _ _).obj (op T)).rightDerivedFunctorSingleUnit 0)

/-- The map `globalSectionsToDerivedSections` is the pullback of sections followed by the comparison
of sections with derived sections. -/
lemma globalSectionsToDerivedSections_def (T : Over X) :
    globalSectionsToDerivedSections c T =
      Functor.whiskerRight (globalSectionsToSheafSections c T) (singleFunctor _ 0) ≫
        Functor.whiskerLeft (perfectionBundleSheaf c)
          (((sheafSections _ _).obj (op T)).rightDerivedFunctorSingleUnit 0) :=
  (rfl)

section

variable [HasDerivedCategory.{w₂}
  (Sheaf ((PerfectQCQSScheme.vTopology p).uliftHom.over Y) AddCommGrpCat.{u + 1})]

/-- **Comparison of the two v-sites.** Let `c : X^perf ⟶ Y` be an isomorphism, `E` a finite locally
free module on `Y`, and `T` a quasi-compact quasi-separated scheme over `X`. The derived sections of
`E` over `T`, for the site of all quasi-compact quasi-separated schemes over `X`, are its derived
sections over `T^perf`, for the site of perfect schemes over `Y`. The isomorphism is natural in
`E`. -/
noncomputable def derivedSectionsPerfectionIso [IsIso c] (T : Over X) :
    perfectionBundleSheaf c ⋙ singleFunctor _ 0 ⋙
        ((vTopology p).uliftHom.over X).derivedSections.{u + 1} T ≅
      PerfectQCQSScheme.bundleSheaf Y ⋙ singleFunctor _ 0 ⋙
        ((PerfectQCQSScheme.vTopology p).uliftHom.over Y).derivedSections.{u + 1}
          ((overPerfection c).obj T) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (PerfectQCQSScheme.bundleSheaf Y)
    (asIso ((sheafRestrictPerfection c).asEquivalence.symm.toAdjunction.derivedSectionsPushforward
      T))

/-- The isomorphism `derivedSectionsPerfectionIso` is compatible with the comparisons of sections
with derived sections, over `T` and over `T^perf`. -/
@[reassoc]
theorem rightDerivedFunctorSingleUnit_app_comp_derivedSectionsPerfectionIso_hom_app [IsIso c]
    (T : Over X) (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj Y).obj) :
    (((sheafSections ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1}).obj
        (op T)).rightDerivedFunctorSingleUnit 0).app ((perfectionBundleSheaf c).obj E) ≫
          (derivedSectionsPerfectionIso c T).hom.app E =
      (singleFunctor _ 0).map (((overPerfection c).sheafSectionsPushforwardIso
          ((vTopology p).uliftHom.over X) _ _ T).hom.app
            ((PerfectQCQSScheme.bundleSheaf Y).obj E)) ≫
        (((sheafSections ((PerfectQCQSScheme.vTopology p).uliftHom.over Y) _).obj
          (op ((overPerfection c).obj T))).rightDerivedFunctorSingleUnit 0).app
            ((PerfectQCQSScheme.bundleSheaf Y).obj E) := by
  have h := congr_app ((sheafRestrictPerfection c).asEquivalence.symm.toAdjunction
      |>.whiskerLeft_rightDerivedFunctorSingleUnit_comp_derivedSectionsPushforward T)
        ((PerfectQCQSScheme.bundleSheaf Y).obj E)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp] at h
  simp only [derivedSectionsPerfectionIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, asIso_hom]
  exact (_ ≫= Category.id_comp _).trans h

/-- The isomorphism between the derived sections of `E` over `T` and over `T^perf` is compatible
with the natural maps from the global sections of `E`. -/
theorem globalSectionsToDerivedSections_comp_derivedSectionsPerfectionIso_hom [IsIso c]
    (T : Over X) :
    globalSectionsToDerivedSections c T ≫ (derivedSectionsPerfectionIso c T).hom =
      TauCeti.AlgebraicGeometry.globalSectionsToDerivedSections.{w₂, w₃, u + 1}
        (Scheme.isPerfectQCQS p).ι (PerfectQCQSScheme.vTopology p) Y
        ((overPerfection c).obj T) := by
  ext E : 2
  rw [globalSectionsToDerivedSections_def,
    TauCeti.AlgebraicGeometry.globalSectionsToDerivedSections_def]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]
  rw [rightDerivedFunctorSingleUnit_app_comp_derivedSectionsPerfectionIso_hom_app,
    ← Functor.map_comp_assoc]
  congr 2
  rw [globalSectionsToSheafSections_app, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

end

/-- **Derived v-sections of a vector bundle on an affine scheme.** Let `X` be an affine scheme over
`𝔽_p` and `c : X^perf ⟶ Y` an isomorphism. For every finite locally free module `E` on `Y`, the
natural map `Γ(Y, E)[0] ⟶ RΓ_v(X, E)` is an isomorphism. Here `X` may be replaced by any scheme `T`
isomorphic to `X`; the case of `X` itself is `T = Over.mk (𝟙 X)`. -/
theorem isIso_globalSectionsToDerivedSections [IsAffine (ULiftHom.down.obj X).obj] [IsIso c]
    (T : Over X) [IsIso T.hom] : IsIso (globalSectionsToDerivedSections c T) := by
  let := HasDerivedCategory.standard
    (Sheaf ((PerfectQCQSScheme.vTopology p).uliftHom.over Y) AddCommGrpCat.{u + 1})
  have := isAffine_uliftToPerfectQCQSScheme_obj X
  have : IsAffine (ULiftHom.down.obj Y).obj :=
    have : IsIso (ULiftHom.down.map c).hom :=
      inferInstanceAs (IsIso ((ULiftHom.down ⋙ (Scheme.isPerfectQCQS p).ι).map c))
    .of_isIso (inv (ULiftHom.down.map c).hom)
  have : IsIso ((overPerfection c).obj T).hom :=
    inferInstanceAs (IsIso ((uliftToPerfectQCQSScheme.{u + 1} p).map T.hom ≫ c))
  -- By the comparison of the two sites, it suffices to consider perfect schemes.
  rw [(Iso.eq_comp_inv _).mpr
    (globalSectionsToDerivedSections_comp_derivedSectionsPerfectionIso_hom c T)]
  exact IsIso.comp_isIso'
    (PerfectQCQSScheme.isIso_globalSectionsToDerivedSections ((overPerfection c).obj T))
    (Iso.isIso_inv _)

/-! ### Perfect base schemes -/

section

variable (Y) [HasDerivedCategory.{w₁} (Sheaf ((vTopology p).uliftHom.over
  ((PerfectQCQSScheme.uliftToQCQSCharPScheme.{u + 1} p).obj Y)) AddCommGrpCat.{u + 1})]

/-- Let `Y` be an affine perfect scheme over `𝔽_p`. For every finite locally free module `E` on `Y`,
the natural map `Γ(Y, E)[0] ⟶ RΓ_v(Y, E)` is an isomorphism, where the derived sections are taken on
the site of all quasi-compact quasi-separated schemes over `Y`. For the site of perfect schemes over
`Y`, see `AlgebraicGeometry.PerfectQCQSScheme.isIso_globalSectionsToDerivedSections`. -/
theorem isIso_globalSectionsToDerivedSections_uliftPerfectionIso
    [IsAffine (ULiftHom.down.obj Y).obj] :
    IsIso (globalSectionsToDerivedSections
      ((PerfectQCQSScheme.uliftPerfectionIso.{u + 1} p).hom.app Y) (Over.mk (𝟙 _))) :=
  have : IsAffine (ULiftHom.down.obj ((PerfectQCQSScheme.uliftToQCQSCharPScheme.{u + 1} p).obj
    Y)).obj := ‹IsAffine (ULiftHom.down.obj Y).obj›
  have : IsIso (Over.mk (𝟙 ((PerfectQCQSScheme.uliftToQCQSCharPScheme.{u + 1} p).obj Y))).hom :=
    inferInstanceAs (IsIso (𝟙 _))
  isIso_globalSectionsToDerivedSections _ _

end

/-- **Theorem of Bhatt and Scholze** on the site of all schemes, for Witt vectors of length one. Let
`A` be a perfect ring over `𝔽_p` and `M` a finite projective `A`-module. Then the natural map
`M[0] ⟶ RΓ_v(Spec A, M~)` is an isomorphism, where the derived sections are taken on the site of all
quasi-compact quasi-separated schemes over `Spec A`. The map is the identification
`M ≅ Γ(Spec A, M~)`, followed by the map from global sections to derived sections.

For the site of perfect schemes over `Spec A`, see
`AlgebraicGeometry.PerfectQCQSScheme.isIso_moduleToDerivedSections`. -/
theorem isIso_moduleToDerivedSections (A : CommRingCat.{u}) [(Spec A).IsPerfect p]
    [HasDerivedCategory.{w₁} (Sheaf ((vTopology p).uliftHom.over
      ((PerfectQCQSScheme.uliftToQCQSCharPScheme.{u + 1} p).obj
        (PerfectQCQSScheme.uliftSpec p A))) AddCommGrpCat.{u + 1})] :
    IsIso (Functor.whiskerRight (Functor.whiskerRight
        (FiniteLocallyFreeSheaf.finiteProjectiveGlobalSectionsIso A).hom
          AddCommGrpCat.uliftFunctor.{u + 1}) (singleFunctor _ 0) ≫
      Functor.whiskerLeft (FiniteLocallyFreeSheaf.finiteProjectiveEquiv A).functor
        (globalSectionsToDerivedSections ((PerfectQCQSScheme.uliftPerfectionIso.{u + 1} p).hom.app
          (PerfectQCQSScheme.uliftSpec p A)) (Over.mk (𝟙 _)))) := by
  have : IsAffine (ULiftHom.down.obj (PerfectQCQSScheme.uliftSpec p A)).obj :=
    inferInstanceAs (IsAffine (Spec A))
  have := isIso_globalSectionsToDerivedSections_uliftPerfectionIso (PerfectQCQSScheme.uliftSpec p A)
  exact IsIso.comp_isIso' inferInstance (Functor.isoWhiskerLeft
    (FiniteLocallyFreeSheaf.finiteProjectiveEquiv A).functor (@asIso _ _ _ _ _ this)).isIso_hom

end AlgebraicGeometry.QCQSCharPScheme
