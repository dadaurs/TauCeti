/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.CategoryTheory.Sites.Over.Abelian

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Enough injectives on a localized site

Let `U` be an object of a site `(C, J)`. The left adjoint `Sheaf (J.over U) ⥤ Sheaf J` of the
restriction of abelian sheaves to the localized site `J.over U` is faithful
(`CategoryTheory.Over.faithful_sheafPullback`), because the sections of `F` over `V ⟶ U` are a
direct summand of the sections over `V` of the coproduct extension of `F`. As this left adjoint is
also exact, the localized site has enough injective abelian sheaves if the ambient site does
(`CategoryTheory.Over.enoughInjectives_sheaf_over`), and its `Ext` groups are as small as those of
the ambient site (`CategoryTheory.Over.hasExt_sheaf_over`). For a site which is not essentially
small these properties do not hold automatically, and they need only be assumed for the ambient
site.

## References

* Stacks Project, Section 18.19, Localization (03DJ).
-/

public section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory.Over

universe w v u

namespace TauCeti.CategoryTheory.Over

/-- The inclusion of a summand in the coproduct extension of a presheaf from a slice category is a
monomorphism, for instance for presheaves of abelian groups. -/
instance mono_presheafExtensionι {C : Type u} [Category.{v} C]
    (U : C) {A : Type*} [Category* A] [HasCoproducts.{v} A] [MonoCoprod A] (F : (Over U)ᵒᵖ ⥤ A)
    {X : C} (f : X ⟶ U) : Mono (presheafExtensionι U F f) := by
  let D : Discrete (X ⟶ U) ⥤ A := Discrete.functor (fun f : X ⟶ U ↦ op (Over.mk f)) ⋙ F
  let e : Discrete.functor (fun f : X ⟶ U ↦ F.obj (op (Over.mk f))) ≅ D :=
    Discrete.natIso fun _ ↦ Iso.refl _
  have := MonoCoprod.mono_inj _ ((Cocone.precompose e.hom).obj (colimit.cocone D))
    ((IsColimit.precomposeHomEquiv e _).symm (colimit.isColimit D)) f
  have h : presheafExtensionι U F f ≫ (presheafExtensionEvaluationIso U X).hom.app F =
      Cofan.inj ((Cocone.precompose e.hom).obj (colimit.cocone D)) f :=
    (presheafExtensionι_evaluationIso_hom_app U F f).trans (Category.id_comp _).symm
  exact mono_of_mono_fac h

end TauCeti.CategoryTheory.Over

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The unit of the adjunction between extension from a localized site and restriction to it is a
monomorphism. -/
instance mono_sheafAdjunctionContinuous_unit_app (F : Sheaf (J.over U) AddCommGrpCat.{v}) :
    Mono (((Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{v} (J.over U) J).unit.app
      F) := by
  -- After the identification of the left adjoint with the sheafified coproduct extension, the unit
  -- is the inclusion `ι` of `F` in its coproduct extension followed by sheafification.
  let P := (presheafExtension U).obj F.obj
  let ι : F.obj ⟶ (Over.forget U).op ⋙ P := (presheafExtensionAdjunction U).homEquiv _ _ (𝟙 P)
  have hι (Y : (Over U)ᵒᵖ) : ι.app Y = presheafExtensionι U F.obj Y.unop.hom :=
    (presheafExtensionAdjunction_homEquiv_app U _ Y).trans (Category.comp_id _)
  let η := ((Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{v} (J.over U) J).unit.app F
  let e := (J.overPullback AddCommGrpCat.{v} U).map
    ((sheafPullbackIsoPresheafExtension U J).hom.app F)
  have h : (η ≫ e).hom = ι ≫ Functor.whiskerLeft (Over.forget U).op (toSheafify J P) := by
    ext Y : 2
    refine (sheafPullbackIsoPresheafExtension_unit_app U J F Y).trans ?_
    rw [NatTrans.comp_app, hι]
    -- The unit of the sheafification adjunction is by definition the map `toSheafify`.
    rfl
  have : Presheaf.IsLocallyInjective (J.over U) ι :=
    Presheaf.isLocallyInjective_of_injective _ _ fun Y ↦ by
      rw [hι, ← AddCommGrpCat.mono_iff_injective]
      infer_instance
  have : Sheaf.IsLocallyInjective (η ≫ e) := by
    have : Presheaf.IsLocallyInjective (J.over U)
        (Functor.whiskerLeft (Over.forget U).op (toSheafify J P)) :=
      Presheaf.isLocallyInjective_whisker _ J _ _
    have : Presheaf.IsLocallyInjective (J.over U)
        (ι ≫ Functor.whiskerLeft (Over.forget U).op (toSheafify J P)) := inferInstance
    rwa [Sheaf.IsLocallyInjective, h]
  have := Sheaf.mono_of_isLocallyInjective (η ≫ e)
  exact mono_of_mono η e

/-- Extension of abelian sheaves from a localized site to the ambient site is faithful. -/
instance faithful_sheafPullback :
    ((Over.forget U).sheafPullback AddCommGrpCat.{v} (J.over U) J).Faithful :=
  ((Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{v} (J.over U) J)
    |>.faithful_L_of_mono_unit_app

/-- If there are enough injective abelian sheaves on a site, then there are enough of them on its
localized sites. -/
theorem enoughInjectives_sheaf_over [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] :
    EnoughInjectives (Sheaf (J.over U) AddCommGrpCat.{v}) :=
  .of_adjunction ((Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{v} (J.over U) J)

/-- If there are enough injective abelian sheaves on a site and their `Ext` groups are `w`-small,
then the `Ext` groups of abelian sheaves on its localized sites are `w`-small. -/
theorem hasExt_sheaf_over [HasSheafify (J.over U) AddCommGrpCat.{v}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] :
    HasExt.{w} (Sheaf (J.over U) AddCommGrpCat.{v}) := by
  have := enoughInjectives_sheaf_over J U
  have : LocallySmall.{w} (Sheaf J AddCommGrpCat.{v}) :=
    ⟨fun _ _ ↦ small_of_injective Abelian.Ext.homEquiv₀.symm.injective⟩
  have := locallySmall_of_faithful.{w}
    ((Over.forget U).sheafPullback AddCommGrpCat.{v} (J.over U) J)
  exact hasExt_of_enoughInjectives _

end CategoryTheory.Over
