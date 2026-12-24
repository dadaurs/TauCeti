/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.DerivedSections
public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.GlobalSections

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.AlgebraicGeometry.Cohomology.VTopology.Affine

/-!
# Derived v-sections of vector bundles on affine perfect schemes

Let `A` be a perfect `𝔽_p`-algebra and `M` a finite projective `A`-module. On the site of perfect
quasi-compact quasi-separated schemes `T` over `Spec A` with the v-topology, `M` defines the sheaf
`(h : T ⟶ Spec A) ↦ Γ(T, h^* M~)`. This file proves that the natural map from `M[0]` to the derived
sections `RΓ_v(Spec A, M~)` of this sheaf is an isomorphism
(`AlgebraicGeometry.PerfectQCQSScheme.isIso_moduleToDerivedSections`).

More generally, let `X` be a perfect quasi-compact quasi-separated scheme and `E` a finite locally
free module on `X`.

* If `X` is affine, the natural map `Γ(X, E)[0] ⟶ RΓ_v(X, E)` is an isomorphism
  (`AlgebraicGeometry.PerfectQCQSScheme.isIso_globalSectionsToDerivedSections`).
* If `h : Y ⟶ X` is a perfect scheme over `X` with `Y` affine, the comparison
  `Γ(Y, h^* E)[0] ⟶ RΓ_v(Y, E)` is an isomorphism
  (`AlgebraicGeometry.PerfectQCQSScheme.isIso_rightDerivedFunctorSingleUnit_bundleSheaf`).

These statements are derived from the vanishing of the higher v-cohomology of `E` on affine schemes
(`AlgebraicGeometry.PerfectQCQSScheme.subsingleton_H'_succ_bundleSheaf`), since the cohomology of
derived sections is sheaf cohomology.

The derived sections are objects of the derived category of abelian groups. As for
`AlgebraicGeometry.PerfectQCQSScheme.bundleSheaf`, the groups are lifted to `Type (u + 1)`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), for Witt vectors of length one.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory TauCeti TauCeti.AlgebraicGeometry

universe w₁ w₂ u

namespace AlgebraicGeometry.PerfectQCQSScheme

variable {p : ℕ} [Fact p.Prime] {X : ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p)}
  [HasDerivedCategory.{w₁} (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{u + 1}]

/-- Let `E` be a finite locally free module on a perfect quasi-compact quasi-separated scheme `X`
over `𝔽_p`, and `Y` an affine perfect scheme over `X`. Then the comparison of the sections over `Y`
of the v-sheaf attached to `E` with its derived sections over `Y` is an isomorphism. -/
theorem isIso_rightDerivedFunctorSingleUnit_bundleSheaf
    (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj X).obj) (Y : Over X)
    [IsAffine (ULiftHom.down.obj Y.left).obj] :
    IsIso ((((sheafSections ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1}).obj
      (op Y)).rightDerivedFunctorSingleUnit 0).app ((bundleSheaf X).obj E)) := by
  let := hasExt_of_enoughInjectives.{u + 1}
    (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})
  exact (GrothendieckTopology.isIso_rightDerivedFunctorSingleUnit_sheafSections_iff
    ((vTopology p).uliftHom.over X) _ _).mpr
    fun n ↦ subsingleton_H'_succ_bundleSheaf E n Y

/-- **Derived v-sections of a vector bundle on an affine perfect scheme.** Let `X` be an affine
perfect scheme over `𝔽_p`. For every finite locally free module `E` on `X`, the natural map
`Γ(X, E)[0] ⟶ RΓ_v(X, E)` is an isomorphism. Here `X` may be replaced by any scheme `T` isomorphic
to `X`; the case of `X` itself is `T = Over.mk (𝟙 X)`. -/
theorem isIso_globalSectionsToDerivedSections [IsAffine (ULiftHom.down.obj X).obj] (T : Over X)
    [IsIso T.hom] :
    IsIso (globalSectionsToDerivedSections.{w₁, w₂, u + 1} (Scheme.isPerfectQCQS p).ι
      (vTopology p) X T) := by
  have : IsAffine (ULiftHom.down.obj T.left).obj :=
    have : IsIso (ULiftHom.down.map T.hom).hom :=
      inferInstanceAs (IsIso ((ULiftHom.down ⋙ (Scheme.isPerfectQCQS p).ι).map T.hom))
    .of_isIso (ULiftHom.down.map T.hom).hom
  exact TauCeti.AlgebraicGeometry.isIso_globalSectionsToDerivedSections
    (Scheme.isPerfectQCQS p).ι (vTopology p) X T fun E ↦
      isIso_rightDerivedFunctorSingleUnit_bundleSheaf E T

/-! ### Finite projective modules over a perfect ring -/

section

variable (p) (A : CommRingCat.{u}) [(Spec A).IsPerfect p]

/-- The spectrum of a perfect ring `A` over `𝔽_p`, as an object of the category of perfect schemes
with lifted morphisms. -/
noncomputable abbrev uliftSpec : ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p) :=
  ULiftHom.up.obj ⟨Spec A, Scheme.isPerfectQCQS_iff.mpr ⟨inferInstance, inferInstance, ‹_›⟩⟩

variable [HasDerivedCategory.{w₁}
  (Sheaf ((vTopology p).uliftHom.over (uliftSpec p A)) AddCommGrpCat.{u + 1})]

/-- For a perfect ring `A` over `𝔽_p`, the natural map `M[0] ⟶ RΓ_v(Spec A, M~)` from a finite
projective `A`-module `M` to the derived v-sections of the vector bundle attached to `M`. It is the
identification `M ≅ Γ(Spec A, M~)`, followed by the map from global sections to derived
sections. -/
noncomputable def moduleToDerivedSections :
    (((finiteProjectiveModules A).ι ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) ⋙
        AddCommGrpCat.uliftFunctor.{u + 1}) ⋙ singleFunctor AddCommGrpCat.{u + 1} 0 ⟶
      (FiniteLocallyFreeSheaf.finiteProjectiveEquiv A).functor ⋙ bundleSheaf (uliftSpec p A) ⋙
        singleFunctor _ 0 ⋙
          ((vTopology p).uliftHom.over _).derivedSections.{u + 1} (Over.mk (𝟙 (uliftSpec p A))) :=
  Functor.whiskerRight (Functor.whiskerRight
      (FiniteLocallyFreeSheaf.finiteProjectiveGlobalSectionsIso A).hom _) _ ≫
    Functor.whiskerLeft (FiniteLocallyFreeSheaf.finiteProjectiveEquiv A).functor
      (globalSectionsToDerivedSections.{w₁, w₂, u + 1} (Scheme.isPerfectQCQS p).ι (vTopology p)
        (uliftSpec p A) (Over.mk (𝟙 _)))

/-- The map `moduleToDerivedSections` is the identification of `M` with the global sections of `M~`,
followed by the map from global sections to derived sections. -/
lemma moduleToDerivedSections_def :
    moduleToDerivedSections.{w₁, w₂} p A =
      Functor.whiskerRight (Functor.whiskerRight
          (FiniteLocallyFreeSheaf.finiteProjectiveGlobalSectionsIso A).hom _) _ ≫
        Functor.whiskerLeft (FiniteLocallyFreeSheaf.finiteProjectiveEquiv A).functor
          (globalSectionsToDerivedSections.{w₁, w₂, u + 1} (Scheme.isPerfectQCQS p).ι (vTopology p)
            (uliftSpec p A) (Over.mk (𝟙 _))) :=
  (rfl)

/-- **Theorem of Bhatt and Scholze**, for Witt vectors of length one. Let `A` be a perfect ring over
`𝔽_p` and `M` a finite projective `A`-module. Then the natural map `M[0] ⟶ RΓ_v(Spec A, M~)` is an
isomorphism. -/
theorem isIso_moduleToDerivedSections : IsIso (moduleToDerivedSections.{w₁, w₂} p A) := by
  have : IsAffine (ULiftHom.down.obj (uliftSpec p A)).obj := inferInstanceAs (IsAffine (Spec A))
  have : IsIso (Over.mk (𝟙 (uliftSpec p A))).hom := inferInstanceAs (IsIso (𝟙 _))
  have := isIso_globalSectionsToDerivedSections.{w₁, w₂} (Over.mk (𝟙 (uliftSpec p A)))
  exact IsIso.comp_isIso' inferInstance (Functor.isoWhiskerLeft
    (FiniteLocallyFreeSheaf.finiteProjectiveEquiv A).functor (@asIso _ _ _ _ _ this)).isIso_hom

end

end AlgebraicGeometry.PerfectQCQSScheme
