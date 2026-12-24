/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Acyclic
import TauCeti.CategoryTheory.Abelian.RightDerived
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution

/-!
# Derived sections of abelian sheaves

Let `(C, J)` be a site and `U` an object of `C`. The derived sections
`RΓ(U, -) : D(Sheaf J Ab) ⥤ D(Ab)` (`CategoryTheory.GrothendieckTopology.derivedSections`) are the
right derived functor of the sections over `U` on unbounded complexes. For an abelian sheaf `F` this
file identifies the cohomology of `RΓ(U, F[0])` with Mathlib's cohomology groups `Hⁿ(U, F)`
(`CategoryTheory.Sheaf.H'`), naturally in `F`, and with `CategoryTheory.Sheaf.H` if `U` is terminal.
In degree zero the identification is that of `H⁰(U, F)` with the sections of `F` over `U`.

The comparison goes through the classical right derived functors. Those of the inclusion of sheaves
into presheaves are the cohomology presheaves `U ↦ Hⁿ(U, F)`, because the presheaves of sections of
an injective resolution compute them (`CategoryTheory.Sheaf.H'.homologyIsoCohomologyPresheaf`), and
evaluation of presheaves at `U` is exact.

As a consequence, the comparison `F(U)[0] ⟶ RΓ(U, F[0])` is an isomorphism if and only if `Hⁿ(U, F)`
vanishes for all `n > 0`.

## Main declarations

* `CategoryTheory.GrothendieckTopology.derivedSections`: the functor `RΓ(U, -)`.
* `CategoryTheory.GrothendieckTopology.sheafToPresheafRightDerivedIso`,
  `CategoryTheory.GrothendieckTopology.rightDerivedSheafSectionsIso`: the classical right derived
  functors of the inclusion into presheaves and of the sections over `U`.
* `CategoryTheory.GrothendieckTopology.derivedSectionsHomologyIso`,
  `CategoryTheory.GrothendieckTopology.derivedSectionsHomologyIsoFunctorH`: the cohomology of
  `RΓ(U, F[0])`.
* `CategoryTheory.GrothendieckTopology.isIso_rightDerivedFunctorSingleUnit_sheafSections_iff`: the
  criterion for `F(U)[0] ≅ RΓ(U, F[0])`.

## References

* [Stacks Project, Lemma 21.7.4 (Tag 072W)](https://stacks.math.columbia.edu/tag/072W), for the
  cohomology presheaves.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite DerivedCategory TauCeti.CategoryTheory

universe w w₁ w₂ v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section

variable [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{w₁} (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{w}]
  [TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]

/-- Derived sections over an object `U` of a site, `RΓ(U, -) : D(Sheaf J Ab) ⥤ D(Ab)`: the right
derived functor of the sections over `U` on unbounded complexes of abelian sheaves. -/
abbrev derivedSections (U : C) :
    DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤ DerivedCategory AddCommGrpCat.{w} :=
  ((sheafSections J AddCommGrpCat.{w}).obj (op U)).rightDerivedFunctor

end

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]

omit [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})] in
variable {J} in
/-- The terms of an injective resolution have no cohomology in positive degrees. -/
private lemma subsingleton_H'_succ_of_injective {F : Sheaf J AddCommGrpCat.{v}}
    (R : InjectiveResolution F) (V : C) (j k : ℕ) :
    Subsingleton ((R.cocomplex.X j).H' (k + 1) V) :=
  Abelian.Ext.subsingleton_of_injective _ _ _

variable {J} in
/-- The presheaves of sections of an injective resolution of `F` compute the cohomology presheaves
of `F`. -/
private def homologyPresheafComplexIso {F : Sheaf J AddCommGrpCat.{v}} (R : InjectiveResolution F)
    (n : ℕ) : R.presheafComplex.homology n ≅ F.cohomologyPresheaf n :=
  -- The equation `d ∘ ι = 0` is stated separately, because it determines the type of `R.exact₀`.
  have h : R.ι.f 0 ≫ R.cocomplex.d 0 1 = 0 := R.ι_f_zero_comp_complex_d
  Sheaf.H'.homologyIsoCohomologyPresheaf (F := F) (R.ι.f 0) h R.exact₀ R.cocomplex_exactAt_succ
    (subsingleton_H'_succ_of_injective R) n

/-- The right derived functors of the inclusion of abelian sheaves into presheaves are the
cohomology presheaves `U ↦ Hⁿ(U, F)`, naturally in the sheaf `F`. -/
def sheafToPresheafRightDerivedIso (n : ℕ) :
    (sheafToPresheaf J AddCommGrpCat.{v}).rightDerived n ≅ Sheaf.cohomologyPresheafFunctor J n :=
  NatIso.ofComponents (fun F ↦ (injectiveResolution F).isoRightDerivedObj _ n ≪≫
      homologyPresheafComplexIso (injectiveResolution F) n) fun {F G} f ↦ by
    have h : (injectiveResolution F).ι.f 0 ≫
        (InjectiveResolution.desc f (injectiveResolution G) (injectiveResolution F)).f 0 =
        f ≫ (injectiveResolution G).ι.f 0 := by
      simp
    dsimp only [Iso.trans_hom]
    rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f _ _ _ h, Category.assoc]
    congr 1
    exact Sheaf.H'.homologyMap_comp_homologyIsoCohomologyPresheaf_hom _ _ _ _ _ _ _ _ _ _ _ h

/-- In degree zero, `sheafToPresheafRightDerivedIso` identifies a section `s` of `F` over `U`,
regarded in the zeroth right derived functor, with its class in `H⁰(U, F)`. -/
lemma sheafToPresheafRightDerivedIso_hom_app_toRightDerivedZero_app (F : Sheaf J AddCommGrpCat.{v})
    (U : C) (s : F.obj.obj (op U)) :
    ((J.sheafToPresheafRightDerivedIso 0).hom.app F).app (op U)
        (((sheafToPresheaf J AddCommGrpCat.{v}).toRightDerivedZero.app F).app (op U) s) =
      (cohomologyZeroSectionsEquiv F U).symm s := by
  let R := injectiveResolution F
  let P := (sheafToPresheaf J AddCommGrpCat.{v})
  have h : P.toRightDerivedZero.app F ≫ (R.isoRightDerivedObj P 0).hom =
      R.toRightDerivedZero' P ≫ HomologicalComplex.homologyπ _ 0 := by
    rw [R.toRightDerivedZero_eq]
    simp
  rw [AddEquiv.eq_symm_apply]
  -- By construction, `sheafToPresheafRightDerivedIso` is computed with the resolution `R`.
  have h' : ((J.sheafToPresheafRightDerivedIso 0).hom.app F).app (op U)
        ((P.toRightDerivedZero.app F).app (op U) s) =
      (homologyPresheafComplexIso R 0).hom.app (op U)
        ((R.presheafComplex.homologyπ 0).app (op U) ((R.toRightDerivedZero' P).app (op U) s)) := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) s
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at this
    rw [← this]
    rfl
  rw [h', homologyPresheafComplexIso,
    Sheaf.H'.homologyIsoCohomologyPresheaf_hom_app_homologyπ_apply]
  refine Sheaf.H'.cohomologyZeroSectionsEquiv_resolutionClass _ _ _ _ _ _ _ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (R.toRightDerivedZero'_comp_iCycles P) (op U)) s).symm

/-- The right derived functors of the sections over `U` are the cohomology groups `Hⁿ(U, F)`,
naturally in the abelian sheaf `F`. -/
def rightDerivedSheafSectionsIso (U : C) (n : ℕ) :
    ((sheafSections J AddCommGrpCat.{v}).obj (op U)).rightDerived n ≅
      Sheaf.cohomologyPresheafFunctor J n ⋙ (evaluation _ _).obj (op U) :=
  ((sheafToPresheaf J AddCommGrpCat.{v}).rightDerivedCompIso
      ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)) (𝟭 _)
      ((sheafSections J AddCommGrpCat.{v}).obj (op U)) (Iso.refl _) n).symm ≪≫
    Functor.isoWhiskerRight (J.sheafToPresheafRightDerivedIso n) _

/-- In degree zero, `rightDerivedSheafSectionsIso` identifies a section `s` of `F` over `U`,
regarded in the zeroth right derived functor, with its class in `H⁰(U, F)`. -/
lemma rightDerivedSheafSectionsIso_hom_app_toRightDerivedZero_app (F : Sheaf J AddCommGrpCat.{v})
    (U : C) (s : F.obj.obj (op U)) :
    (J.rightDerivedSheafSectionsIso U 0).hom.app F
        (((sheafSections J AddCommGrpCat.{v}).obj (op U)).toRightDerivedZero.app F s) =
      (cohomologyZeroSectionsEquiv F U).symm s := by
  rw [← sheafToPresheafRightDerivedIso_hom_app_toRightDerivedZero_app]
  let c := (sheafToPresheaf J AddCommGrpCat.{v}).rightDerivedCompIso
      ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)) (𝟭 _)
      ((sheafSections J AddCommGrpCat.{v}).obj (op U)) (Iso.refl _) 0
  have h : ((sheafSections J AddCommGrpCat.{v}).obj (op U)).toRightDerivedZero.app F ≫
      c.inv.app F =
        ((sheafToPresheaf J AddCommGrpCat.{v}).toRightDerivedZero.app F).app (op U) := by
    have := (sheafToPresheaf J AddCommGrpCat.{v}
      ).map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app
        ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)) (𝟭 _)
        ((sheafSections J AddCommGrpCat.{v}).obj (op U)) (Iso.refl _) F
    rw [← cancel_mono (c.hom.app F), Category.assoc, Iso.inv_hom_id_app]
    exact ((Category.comp_id _).trans (Category.id_comp _).symm).trans this.symm
  exact congrArg (((J.sheafToPresheafRightDerivedIso 0).hom.app F).app (op U))
    (ConcreteCategory.congr_hom h s)

variable [HasDerivedCategory.{w₁} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{v}]
  [TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]

/-- **The cohomology of derived sections is sheaf cohomology**: `Hⁿ(RΓ(U, F[0])) ≅ Hⁿ(U, F)`,
naturally in the abelian sheaf `F`. -/
def derivedSectionsHomologyIso (U : C) (n : ℕ) :
    singleFunctor _ 0 ⋙ J.derivedSections U ⋙ homologyFunctor AddCommGrpCat.{v} n ≅
      Sheaf.cohomologyPresheafFunctor J n ⋙ (evaluation _ _).obj (op U) :=
  ((sheafSections J AddCommGrpCat.{v}).obj (op U)).rightDerivedFunctorHomologyIso n ≪≫
    J.rightDerivedSheafSectionsIso U n

/-- In degree zero, `derivedSectionsHomologyIso` is the identification of `H⁰(U, F)` with the
sections of `F` over `U`: it sends the image of a section `s` under the comparison
`F(U)[0] ⟶ RΓ(U, F[0])` to the class of `s`. -/
lemma derivedSectionsHomologyIso_hom_app_rightDerivedFunctorSingleUnit
    (F : Sheaf J AddCommGrpCat.{v}) (U : C) (s : F.obj.obj (op U)) :
    (J.derivedSectionsHomologyIso U 0).hom.app F ((homologyFunctor AddCommGrpCat.{v} 0).map
        ((((sheafSections J AddCommGrpCat.{v}).obj (op U)).rightDerivedFunctorSingleUnit 0).app F)
        ((singleFunctorCompHomologyFunctorIso AddCommGrpCat.{v} 0).inv.app _ s)) =
      (cohomologyZeroSectionsEquiv F U).symm s := by
  rw [← rightDerivedSheafSectionsIso_hom_app_toRightDerivedZero_app,
    Functor.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit]
  -- Both sides apply the same three morphisms to `s`.
  rfl

/-- For a terminal object `T`, the cohomology of `RΓ(T, F[0])` is the cohomology `Hⁿ(F)` of the
site, naturally in the abelian sheaf `F`. -/
def derivedSectionsHomologyIsoFunctorH {T : C} (hT : IsTerminal T) (n : ℕ) :
    singleFunctor _ 0 ⋙ J.derivedSections T ⋙ homologyFunctor AddCommGrpCat.{v} n ≅
      Sheaf.functorH J n :=
  J.derivedSectionsHomologyIso T n ≪≫ Sheaf.cohomologyPresheafEvaluationIsoFunctorH J n hT

/-- The isomorphism `derivedSectionsHomologyIsoFunctorH` is the isomorphism of the cohomology of
`RΓ(T, F[0])` with `Hⁿ(T, F)`, followed by the identification of `Hⁿ(T, F)` with `Hⁿ(F)` for the
terminal object `T`. -/
lemma derivedSectionsHomologyIsoFunctorH_hom_app {T : C} (hT : IsTerminal T) (n : ℕ)
    (F : Sheaf J AddCommGrpCat.{v}) :
    (J.derivedSectionsHomologyIsoFunctorH hT n).hom.app F =
      (J.derivedSectionsHomologyIso T n).hom.app F ≫
        (Sheaf.cohomologyPresheafEvaluationIsoFunctorH J n hT).hom.app F :=
  (rfl)

/-- For an abelian sheaf `F` and an object `U`, the comparison `F(U)[0] ⟶ RΓ(U, F[0])` is an
isomorphism if and only if the cohomology groups `Hⁿ(U, F)` vanish for all `n > 0`. -/
theorem isIso_rightDerivedFunctorSingleUnit_sheafSections_iff (F : Sheaf J AddCommGrpCat.{v})
    (U : C) :
    IsIso ((((sheafSections J AddCommGrpCat.{v}).obj (op U)).rightDerivedFunctorSingleUnit 0).app
      F) ↔ ∀ n : ℕ, Subsingleton (F.H' (n + 1) U) := by
  have : PreservesFiniteLimits ((sheafSections J AddCommGrpCat.{v}).obj (op U)) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{v} ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)))
  rw [Functor.isIso_rightDerivedFunctorSingleUnit_zero_app_iff]
  exact forall_congr' fun n ↦ ((J.rightDerivedSheafSectionsIso U (n + 1)).app F).isZero_iff.trans
    AddCommGrpCat.isZero_iff_subsingleton

end CategoryTheory.GrothendieckTopology
