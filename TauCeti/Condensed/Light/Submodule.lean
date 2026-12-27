/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.Module
public import Mathlib.CategoryTheory.Sites.Subsheaf

import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import TauCeti.Topology.Category.LightProfinite.EffectiveEpi

/-!
# Light condensed modules and their morphisms from sections

Let `M` be a light condensed `R`-module. A family of submodules `W S` of the sections `M(S)`, for
all light profinite sets `S`, which is stable under restriction and local for finite jointly
surjective families, is a light condensed module (`LightCondMod.ofSubmodules`), with an inclusion
into `M` (`LightCondMod.ofSubmodulesι`) whose image on sections over `S` is `W S`.

When `R` is a quotient of `ℤ`, additive maps between `R`-modules are linear, so a morphism of light
condensed `R`-modules can be given by additive maps on sections which commute with restriction
(`LightCondMod.homOfAddMonoidHom`), or by its graph
(`LightCondMod.exists_hom_of_forall_existsUnique`).
-/

public section

universe u

open CategoryTheory Opposite Limits

namespace LightCondMod

section Submodules

variable {R : Type u} [Ring R] {M : LightCondMod.{u} R}
  (W : ∀ S : LightProfinite.{u}, Submodule R (M.obj.obj (op S)))
  (hW : ∀ ⦃S T : LightProfinite.{u}⦄ (f : T ⟶ S), ∀ x ∈ W S, M.obj.map f.op x ∈ W T)

/-- The presheaf of modules of a family of submodules stable under restriction. -/
private def submodulePresheaf : LightProfinite.{u}ᵒᵖ ⥤ ModuleCat.{u} R where
  obj S := ModuleCat.of R (W S.unop)
  map f := ModuleCat.ofHom ((M.obj.map f).hom.restrict (hW f.unop))
  map_id S := by
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Subtype.ext (ConcreteCategory.congr_hom (M.obj.map_id S) x.val))
  map_comp f g := by
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Subtype.ext (ConcreteCategory.congr_hom (M.obj.map_comp f g) x.val))

/-- The underlying presheaf of sets, as a subfunctor of the sections of `M`. -/
private def submoduleSubfunctor : Subfunctor (M.obj ⋙ forget (ModuleCat.{u} R)) where
  obj S := {x | x ∈ W S.unop}
  map f _ hx := hW f.unop _ hx

variable (hW' : ∀ ⦃S : LightProfinite.{u}⦄ (x : M.obj.obj (op S)) (α : Type) [Finite α]
  (T : α → LightProfinite.{u}) (π : (a : α) → T a ⟶ S), (∀ s, ∃ a t, π a t = s) →
    (∀ a, M.obj.map (π a).op x ∈ W (T a)) → x ∈ W S)

include hW' in
private lemma isSheaf_submodulePresheaf :
    Presheaf.IsSheaf (coherentTopology LightProfinite.{u}) (submodulePresheaf W hW) := by
  apply Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp _ (forget (ModuleCat.{u} R))
  have hM : Presheaf.IsSheaf (coherentTopology LightProfinite.{u})
      (M.obj ⋙ forget (ModuleCat.{u} R)) :=
    ((LightCondensed.forget R).obj M).property
  have h : Presheaf.IsSheaf (coherentTopology LightProfinite.{u})
      (submoduleSubfunctor W hW).toFunctor := by
    rw [isSheaf_iff_isSheaf_of_type, Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1
      hM)]
    intro S g hg
    obtain ⟨ι, _, X, π, hπ, h⟩ := (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily _).1 hg
    exact hW' g ι X π (LightProfinite.exists_apply_eq_of_effectiveEpiFamily π) h
  exact h

/-- The light condensed module of a family of submodules `W S` of the sections `M(S)`, stable under
restriction and local for finite jointly surjective families. -/
def ofSubmodules : LightCondMod.{u} R :=
  ⟨submodulePresheaf W hW, isSheaf_submodulePresheaf W hW hW'⟩

/-- The inclusion of the light condensed module of a family of submodules. -/
def ofSubmodulesι : ofSubmodules W hW hW' ⟶ M :=
  ⟨{ app S := ModuleCat.ofHom (W S.unop).subtype }⟩

/-- The inclusion of the module of a family of submodules is injective on sections. -/
lemma ofSubmodulesι_injective (S : LightProfinite.{u}) :
    Function.Injective ((ofSubmodulesι W hW hW').hom.app (op S)) :=
  Subtype.val_injective

/-- The sections of `M` in the image of the inclusion are those in the submodules. -/
lemma exists_ofSubmodulesι_eq_iff {S : LightProfinite.{u}} {x : M.obj.obj (op S)} :
    (∃ y, (ofSubmodulesι W hW hW').hom.app (op S) y = x) ↔ x ∈ W S :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

end Submodules

variable {R : Type u} [Ring R] {M N : LightCondMod.{u} R}

/-- For a quotient `R` of `ℤ`, the morphism of light condensed `R`-modules given by additive maps on
sections which commute with restriction. -/
def homOfAddMonoidHom (hR : Function.Surjective (Int.cast : ℤ → R))
    (φ : ∀ S : LightProfinite.{u}, M.obj.obj (op S) →+ N.obj.obj (op S))
    (hφ : ∀ ⦃S T : LightProfinite.{u}⦄ (f : T ⟶ S) (x : M.obj.obj (op S)),
      φ T (M.obj.map f.op x) = N.obj.map f.op (φ S x)) : M ⟶ N :=
  ⟨{ app S := ModuleCat.ofHom
      { toFun := φ S.unop
        map_add' := map_add _
        map_smul' r x := by
          obtain ⟨n, rfl⟩ := hR r
          simp only [Int.cast_smul_eq_zsmul, map_zsmul, RingHom.id_apply] }
     naturality S T f := by
      ext x
      exact hφ f.unop x }⟩

/-- The morphism `homOfAddMonoidHom` is given by the additive maps on sections. -/
@[simp]
lemma homOfAddMonoidHom_hom_app (hR : Function.Surjective (Int.cast : ℤ → R))
    (φ : ∀ S : LightProfinite.{u}, M.obj.obj (op S) →+ N.obj.obj (op S))
    (hφ : ∀ ⦃S T : LightProfinite.{u}⦄ (f : T ⟶ S) (x : M.obj.obj (op S)),
      φ T (M.obj.map f.op x) = N.obj.map f.op (φ S x)) (S : LightProfinite.{u})
    (x : M.obj.obj (op S)) : (homOfAddMonoidHom hR φ hφ).hom.app (op S) x = φ S x := (rfl)

/-- For a quotient `R` of `ℤ`, a relation between the sections of `M` and `N`, which is compatible
with addition and restriction and relates every section of `M` to exactly one section of `N`, is the
graph of a morphism. -/
lemma exists_hom_of_forall_existsUnique (hR : Function.Surjective (Int.cast : ℤ → R))
    (ρ : ∀ S : LightProfinite.{u}, M.obj.obj (op S) → N.obj.obj (op S) → Prop)
    (h : ∀ S x, ∃ y, ρ S x y) (h' : ∀ {S x y y'}, ρ S x y → ρ S x y' → y = y')
    (hadd : ∀ {S x x' y y'}, ρ S x y → ρ S x' y' → ρ S (x + x') (y + y'))
    (hmap : ∀ {S T : LightProfinite.{u}} (f : T ⟶ S) {x y}, ρ S x y →
      ρ T (M.obj.map f.op x) (N.obj.map f.op y)) :
    ∃ f : M ⟶ N, ∀ S x, ρ S x (f.hom.app (op S) x) := by
  choose φ hφ using h
  refine ⟨homOfAddMonoidHom hR (fun S ↦ AddMonoidHom.mk' (φ S) fun x x' ↦
    h' (hφ _ _) (hadd (hφ _ _) (hφ _ _))) fun S T f x ↦ h' (hφ _ _) (hmap f (hφ _ _)), ?_⟩
  exact hφ

end LightCondMod
