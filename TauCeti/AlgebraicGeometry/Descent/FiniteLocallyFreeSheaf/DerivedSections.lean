/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Sections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.DerivedSections.Basic

/-!
# The map from the sections of a vector bundle to its derived sections on a site

Let `q : D ⥤ Scheme` be a functor from a site `(D, K)` on which morphisms of finite locally free
modules satisfy descent. A finite locally free module `E` on `q X` gives the abelian sheaf
`(h : T ⟶ X) ↦ Γ(q T, (q h)^* E)` on the slice over `X`
(`TauCeti.AlgebraicGeometry.uliftSectionsSheafOver`). For an object `T` of this slice, this file
constructs the natural map from the global sections of `E` to the derived sections over `T`,

`Γ(q X, E)[0] ⟶ RΓ(T, E)`,

in the derived category of abelian groups
(`TauCeti.AlgebraicGeometry.globalSectionsToDerivedSections`). It is the pullback of sections along
`T ⟶ X`, followed by the comparison of sections with derived sections. If `T ⟶ X` is an isomorphism
and the comparisons of sections with derived sections over `T` are isomorphisms, then so is this map
(`TauCeti.AlgebraicGeometry.isIso_globalSectionsToDerivedSections`).

As for the sheaf, the groups are lifted to a larger universe.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory
open TauCeti.AlgebraicGeometry.Descent

universe w₁ w₂ w u v u'

namespace TauCeti.AlgebraicGeometry

variable {D : Type u'} [Category.{v} D] (q : D ⥤ Scheme.{u})

/-- For an object `h : T ⟶ X` of the slice over `X`, the pullback of sections
`Γ(q X, N) ⟶ Γ(q T, (q h)^* N)`, natural in the module `N` on `q X`. -/
def pullbackGlobalSections {X : D} (T : Over X) :
    Scheme.Modules.toPresheaf (q.obj X) ⋙ (evaluation _ _).obj (op ⊤) ⟶
      sectionsPresheafOver q X ⋙ (evaluation _ _).obj (op T) where
  app N := AddCommGrpCat.ofHom ((q.map T.hom).pullbackSections N ⊤).toAddMonoidHom
  naturality N N' φ := by
    ext s
    exact ((q.map T.hom).pullbackSections_naturality N ⊤ φ s).symm

/-- The map `pullbackGlobalSections` is the pullback of sections along `q h`. -/
lemma pullbackGlobalSections_app_apply {X : D} (T : Over X) (N : (q.obj X).Modules) (s : Γ(N, ⊤)) :
    (pullbackGlobalSections q T).app N s = (q.map T.hom).pullbackSections N ⊤ s :=
  (rfl)

variable (K : GrothendieckTopology D)
  [(q.op.toPseudofunctor.comp vectPseudofunctor.{u}).IsPrestack K] (X : ULiftHom.{w} D)

/-- The map from the global sections of a finite locally free module `E` on `q X` to the sections
over `h : T ⟶ X` of the sheaf attached to `E`, natural in `E`: the pullback of sections along
`q h`, lifted to a larger universe. -/
def globalSectionsToSheafSections (T : Over X) :
    (ObjectProperty.ι _ ⋙ Scheme.Modules.toPresheaf _ ⋙ (evaluation _ _).obj (op ⊤)) ⋙
      AddCommGrpCat.uliftFunctor.{w} ⟶
        uliftSectionsSheafOver q K X ⋙ (sheafSections _ _).obj (op T) :=
  Functor.whiskerRight (Functor.whiskerLeft (ObjectProperty.ι _)
    (pullbackGlobalSections q ((Over.post (X := X) ULiftHom.down).obj T))) _

/-- The map `globalSectionsToSheafSections` is the pullback of sections along `q h`. -/
lemma globalSectionsToSheafSections_app_apply (T : Over X)
    (E : FiniteLocallyFreeSheaf (q.obj (ULiftHom.down.obj X))) (s : Γ(E.obj, ⊤)) :
    dsimp% (globalSectionsToSheafSections q K X T).app E (ULift.up s) =
      ULift.up ((q.map (ULiftHom.down.map T.hom)).pullbackSections E.obj ⊤ s) :=
  (rfl)

/-- If `T ⟶ X` is an isomorphism, then the global sections of `E` are the sections over `T` of the
sheaf attached to `E`. -/
instance isIso_globalSectionsToSheafSections (T : Over X) [IsIso T.hom] :
    IsIso (globalSectionsToSheafSections q K X T) := by
  have (N : (q.obj (ULiftHom.down.obj X)).Modules) :
      IsIso ((pullbackGlobalSections q ((Over.post (X := X) ULiftHom.down).obj T)).app N) := by
    have : IsIso (q.map (ULiftHom.down.map T.hom)) := inferInstance
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ((q.map (ULiftHom.down.map T.hom)).bijective_pullbackSections_of_le_opensRange N ⊤
        (Scheme.Hom.opensRange_of_isIso _).ge)
  have := NatIso.isIso_of_isIso_app
    (pullbackGlobalSections q ((Over.post (X := X) ULiftHom.down).obj T))
  exact inferInstanceAs (IsIso (Functor.whiskerRight _ _))

variable [HasSheafify (K.uliftHom.over X) AddCommGrpCat.{max u w}]
  [HasDerivedCategory.{w₁} (Sheaf (K.uliftHom.over X) AddCommGrpCat.{max u w})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{max u w}]
  [TauCeti.HasKInjectiveResolutions (Sheaf (K.uliftHom.over X) AddCommGrpCat.{max u w})]

/-- The natural map `Γ(q X, E)[0] ⟶ RΓ(T, E)` from the global sections of a finite locally free
module `E` on `q X` to the derived sections over `h : T ⟶ X` of the sheaf attached to `E`: the
pullback of sections along `q h`, followed by the comparison of sections with derived sections. -/
def globalSectionsToDerivedSections (T : Over X) :
    ((ObjectProperty.ι _ ⋙ Scheme.Modules.toPresheaf _ ⋙ (evaluation _ _).obj (op ⊤)) ⋙
      AddCommGrpCat.uliftFunctor.{w}) ⋙ singleFunctor _ 0 ⟶
        uliftSectionsSheafOver q K X ⋙ singleFunctor _ 0 ⋙
          (K.uliftHom.over X).derivedSections T :=
  Functor.whiskerRight (globalSectionsToSheafSections q K X T) _ ≫
    Functor.whiskerLeft (uliftSectionsSheafOver q K X)
      (((sheafSections _ _).obj (op T)).rightDerivedFunctorSingleUnit 0)

/-- The map `globalSectionsToDerivedSections` is the pullback of sections followed by the comparison
of sections with derived sections. -/
lemma globalSectionsToDerivedSections_def (T : Over X) :
    globalSectionsToDerivedSections q K X T =
      Functor.whiskerRight (globalSectionsToSheafSections q K X T) (singleFunctor _ 0) ≫
        Functor.whiskerLeft (uliftSectionsSheafOver q K X)
          (((sheafSections _ _).obj (op T)).rightDerivedFunctorSingleUnit 0) :=
  (rfl)

/-- Let `T ⟶ X` be an isomorphism such that, for every finite locally free module `E` on `q X`, the
comparison of the sections over `T` with the derived sections over `T` is an isomorphism. Then the
natural map `Γ(q X, E)[0] ⟶ RΓ(T, E)` is an isomorphism. -/
theorem isIso_globalSectionsToDerivedSections (T : Over X) [IsIso T.hom]
    (h : ∀ E, IsIso ((((sheafSections (K.uliftHom.over X) AddCommGrpCat.{max u w}).obj
      (op T)).rightDerivedFunctorSingleUnit 0).app ((uliftSectionsSheafOver q K X).obj E))) :
    IsIso (globalSectionsToDerivedSections q K X T) := by
  have (E : FiniteLocallyFreeSheaf (q.obj (ULiftHom.down.obj X))) :
      IsIso ((globalSectionsToDerivedSections q K X T).app E) := by
    rw [globalSectionsToDerivedSections, NatTrans.comp_app]
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso ((singleFunctor _ 0).map _))) (h E)
  exact NatIso.isIso_of_isIso_app _

end TauCeti.AlgebraicGeometry
