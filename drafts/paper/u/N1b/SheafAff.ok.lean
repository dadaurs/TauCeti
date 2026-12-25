/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Localization

import TauCeti.AlgebraicGeometry.Modules.LocallyBijective

/-!
# Quasi-coherent sheaves from modules on the affine opens
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The inclusion of the affine opens of a scheme into its opens. -/
abbrev affineOpensInclusion (X : Scheme.{u}) : X.affineOpens ⥤ X.Opens :=
  (Subtype.val_monotone (· ∈ X.affineOpens)).functor

/-- The restriction of an `𝒪_X`-module to the affine opens of `X`. -/
noncomputable abbrev restrictAffineOpens (X : Scheme.{u}) : X.Modules ⥤
    PresheafOfModulesOfCommRing.{u} ((affineOpensInclusion X).op ⋙ X.presheaf) :=
  SheafOfModules.forget _ ⋙
    PresheafOfModules.pushforward₀OfCommRingCat (affineOpensInclusion X) X.presheaf

/-- A morphism of presheaves of modules is an isomorphism if its components are bijective. -/
private theorem isIso_of_forall_bijective {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    {M N : _root_.PresheafOfModules.{u} R} (φ : M ⟶ N) (h : ∀ U, Function.Bijective (φ.app U)) :
    IsIso φ :=
  have (U : Cᵒᵖ) : IsIso (φ.app U) := (ConcreteCategory.isIso_iff_bijective _).mpr (h U)
  (PresheafOfModules.isoMk (fun U ↦ asIso (φ.app U)) fun _ _ f ↦ φ.naturality f).isIso_hom

section Extension

variable (N : PresheafOfModulesOfCommRing.{u} ((affineOpensInclusion X).op ⋙ X.presheaf))

/-- The families of elements of `N` over the affine opens contained in `U` which are compatible with
restriction. -/
private noncomputable def compatibleFamilies (U : X.Opens) : Submodule Γ(X, U)
    (∀ V : {V : X.affineOpens // V.val ≤ U},
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE V.property).op).hom).obj
        (N.obj (op V.val))) where
  carrier := {m | ∀ (V W : {V : X.affineOpens // V.val ≤ U}) (h : W.val ≤ V.val),
    N.map (homOfLE h).op (m V) = m W}
  add_mem' hm hm' V W h :=
    (map_add (N.map (homOfLE h).op).hom _ _).trans (congrArg₂ (· + ·) (hm V W h) (hm' V W h))
  zero_mem' V W h := map_zero (N.map (homOfLE h).op).hom
  smul_mem' r m hm V W h := by
    refine (N.map_smul (homOfLE h).op (X.presheaf.map (homOfLE V.property).op r) (m V)).trans ?_
    refine congrArg₂ (fun (r : Γ(X, W.val.val)) (n : N.obj (op W.val)) ↦ r • n) ?_ (hm V W h)
    exact congr($(X.presheaf.map_comp (homOfLE V.property).op ((affineOpensInclusion X).map (homOfLE h)).op) r).symm

/-- The extension of `N` to a presheaf of modules on all opens, by compatible families. -/
private noncomputable def extension : PresheafOfModulesOfCommRing.{u} X.presheaf where
  obj U := ModuleCat.of _ (compatibleFamilies N U.unop)
  map {U U'} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj
      (ModuleCat.of _ (compatibleFamilies N U'.unop)))
    { toFun m := ⟨fun V ↦ m.val ⟨V.val, V.property.trans f.unop.le⟩,
        fun V W h ↦ m.property ⟨V.val, _⟩ ⟨W.val, _⟩ h⟩
      map_add' _ _ := rfl
      map_smul' r m := Subtype.ext <| funext fun V ↦
        congrArg (fun r : Γ(X, V.val.val) ↦ r • (show N.obj (op V.val) from m.val ⟨V.val, _⟩))
          congr($(X.presheaf.map_comp f (homOfLE V.property).op) r) }
  map_id U := by
    ext m
    rfl
  map_comp f g := by
    ext m
    rfl

/-- On affine opens, the extension of `N` is `N`, by evaluation of a compatible family at the largest
open. -/
private noncomputable def evalHom :
    (PresheafOfModules.pushforward₀OfCommRingCat (affineOpensInclusion X) X.presheaf).obj
      (extension N) ⟶ N where
  app V := ModuleCat.ofHom (X := ModuleCat.of _ (compatibleFamilies N V.unop.val))
    { toFun m := m.val ⟨V.unop, le_rfl⟩
      map_add' _ _ := rfl
      map_smul' r m := congrArg (fun r : Γ(X, V.unop.val) ↦ r • (show N.obj V from m.val ⟨V.unop, le_rfl⟩))
        congr($(X.presheaf.map_id _) r) }
  naturality {V W} f := by
    ext m
    exact (m.property ⟨V.unop, le_rfl⟩ ⟨W.unop, f.unop.le⟩ f.unop.le).symm

private theorem bijective_evalHom_app (V : X.affineOpens) :
    Function.Bijective ((evalHom N).app (op V)) := by
  refine ⟨fun m m' h ↦ Subtype.ext (funext fun W ↦ ?_), fun n ↦
    ⟨⟨fun W ↦ N.map (homOfLE W.property).op n, fun W W' h ↦ ?_⟩, ?_⟩⟩
  · exact (m.property ⟨V, le_rfl⟩ W W.property).symm.trans
      ((congrArg _ h).trans (m'.property ⟨V, le_rfl⟩ W W.property))
  · exact (N.map_comp_apply (homOfLE W.property).op (homOfLE h).op n).symm
  · exact N.map_id_apply (op V) n

/-- `N` is quasi-coherent -/
private theorem isLocalizedModule_extension {V : X.affineOpens} {f : Γ(X, V)}
    (hN : IsLocalizedModule (.powers f)
      (N.map (homOfLE (X.basicOpen_le f) :
        (⟨X.basicOpen f, V.property.basicOpen f⟩ : X.affineOpens) ⟶ V).op).hom) :
    IsLocalizedModule (.powers f)
      ((extension N).map (homOfLE (X.basicOpen_le f)).op).hom := by
  let D : X.affineOpens := ⟨X.basicOpen f, V.property.basicOpen f⟩
  let i : D ⟶ V := homOfLE (X.basicOpen_le f)
  let j := (ModuleCat.restrictScalars (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom).map ((evalHom N).app (op D))
  refine (IsLocalizedModule.comp_iff_of_bijective_left (.powers f) j.hom (bijective_evalHom_app N D)).mp ?_
  have h : j.hom ∘ₗ ((extension N).map (homOfLE (X.basicOpen_le f)).op).hom = (N.map i.op).hom ∘ₗ ((evalHom N).app (op V)).hom := 
    congr(ModuleCat.Hom.hom $((evalHom N).naturality i.op))
  rw [h]
  exact (IsLocalizedModule.comp_iff_of_bijective_right (.powers f) _ (bijective_evalHom_app N V)).mpr hN

end Extension

/-- **Quasi-coherent sheaves from modules on the affine opens.** -/
theorem exists_isQuasicoherent_restrictAffineOpens_iso
    (N : PresheafOfModulesOfCommRing.{u} ((affineOpensInclusion X).op ⋙ X.presheaf))
    (hN : ∀ (V : X.affineOpens) (f : Γ(X, V)), IsLocalizedModule (.powers f)
      (N.map (homOfLE (X.basicOpen_le f) :
        (⟨X.basicOpen f, V.property.basicOpen f⟩ : X.affineOpens) ⟶ V).op).hom) :
    ∃ E : X.Modules, E.IsQuasicoherent ∧ Nonempty ((restrictAffineOpens X).obj E ≅ N) := by
  have hP (V : X.affineOpens) (f : Γ(X, V)) := isLocalizedModule_extension N (hN V f)
  refine ⟨(PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (extension N),
    isQuasicoherent_sheafification_of_isLocalizedModule _ _ (fun V : X.affineOpens ↦ V.property)
      (iSup_affineOpens_eq_top X) hP, ⟨?_⟩⟩
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (extension N)
  have hη (V : X.affineOpens) : Function.Bijective (η.app (op V.val)) :=
    V.property.bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule _ (hP V)
  let ι := PresheafOfModules.pushforward₀OfCommRingCat (affineOpensInclusion X) X.presheaf
  have : IsIso (ι.map η) := isIso_of_forall_bijective _ fun V ↦ hη V.unop
  have : IsIso (evalHom N) := isIso_of_forall_bijective _ fun V ↦ bijective_evalHom_app N V.unop
  exact (asIso (ι.map η)).symm ≪≫ asIso (evalHom N)

end AlgebraicGeometry.Scheme.Modules
