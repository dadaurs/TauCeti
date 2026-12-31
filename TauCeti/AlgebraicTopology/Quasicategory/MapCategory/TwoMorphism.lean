/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory

/-!
# 2-morphisms of quasicategories and the homotopy category of maps

For quasicategories `X` and `Y`, the category of 1-morphisms `X ⟶ Y` in the bicategory of
quasicategories is equivalent to the homotopy category of maps `SSet.MapCategory X Y`. The
equivalence is the identity on objects and sends the 2-morphism represented by a homotopy to the
class of this homotopy. It is compatible with whiskering.

## Main definitions and results

* `SSet.QCat.toMapCategory`: the functor, which is fully faithful.
* `SSet.QCat.toMapCategory_map_whiskerLeft`, `SSet.QCat.toMapCategory_map_whiskerRight`:
  compatibility with whiskering.
-/

public section

universe u

open CategoryTheory Bicategory

namespace SSet.QCat

variable {X Y Z : QCat.{u}}

variable {f g h : X ⟶ Y}

private lemma cls_eq_iff_homotopyClass₂_eq (H H' : Homotopy f.hom g.hom) :
    MapCategory.cls H = MapCategory.cls H' ↔ H.homotopyClass₂ = H'.homotopyClass₂ :=
  MapCategory.cls_eq_iff.trans (Homotopy.homotopyClass₂_eq_iff H H').symm

/-- The class of the homotopies which represent a 2-morphism. -/
noncomputable def toMapCategoryHom (α : f ⟶ g) :
    MapCategory.of f.hom ⟶ MapCategory.of g.hom :=
  MapCategory.cls (Homotopy.homotopyClass₂_surjective α).choose

lemma toMapCategoryHom_homotopyClass₂ (H : Homotopy f.hom g.hom) :
    toMapCategoryHom H.homotopyClass₂ = MapCategory.cls H :=
  (cls_eq_iff_homotopyClass₂_eq _ _).2
    (Homotopy.homotopyClass₂_surjective H.homotopyClass₂).choose_spec

/-- The functor from the category of 1-morphisms between two quasicategories to the homotopy
category of maps. -/
@[expose]
noncomputable def toMapCategory (X Y : QCat.{u}) : (X ⟶ Y) ⥤ MapCategory X.obj Y.obj where
  obj f := .of f.hom
  map α := toMapCategoryHom α
  map_id f := by
    rw [← Homotopy.homotopyClass₂_id, toMapCategoryHom_homotopyClass₂]
    exact MapCategory.cls_eq_eqToHom rfl _ (ihomEdgeEquiv_id_h f.hom)
  map_comp {f g h} α β := by
    obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
    obtain ⟨J, rfl⟩ := Homotopy.homotopyClass₂_surjective β
    obtain ⟨N, hN⟩ := Homotopy.homotopyClass₂_surjective (H.homotopyClass₂ ≫ J.homotopyClass₂)
    rw [← hN, toMapCategoryHom_homotopyClass₂, toMapCategoryHom_homotopyClass₂,
      toMapCategoryHom_homotopyClass₂]
    refine InducedCategory.hom_ext ?_
    rw [InducedCategory.comp_hom, MapCategory.cls_hom, MapCategory.cls_hom, MapCategory.cls_hom]
    exact ((Homotopy.homotopyClass₂_comp_eq_iff H J N).1 hN.symm).symm

@[simp]
lemma toMapCategory_obj (f : X ⟶ Y) : (toMapCategory X Y).obj f = .of f.hom := (rfl)

/-- The functor to the homotopy category of maps sends the 2-morphism represented by a homotopy to
the class of the homotopy. -/
lemma toMapCategory_map_homotopyClass₂ (H : Homotopy f.hom g.hom) :
    (toMapCategory X Y).map H.homotopyClass₂ = MapCategory.cls H :=
  toMapCategoryHom_homotopyClass₂ H

/-- The functor to the homotopy category of maps is fully faithful. -/
lemma bijective_toMapCategory_map (f g : X ⟶ Y) :
    Function.Bijective ((toMapCategory X Y).map : (f ⟶ g) → _) := by
  refine ⟨fun α β h ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
    obtain ⟨J, rfl⟩ := Homotopy.homotopyClass₂_surjective β
    rw [toMapCategory_map_homotopyClass₂, toMapCategory_map_homotopyClass₂] at h
    exact (cls_eq_iff_homotopyClass₂_eq _ _).1 h
  · obtain ⟨H, rfl⟩ := MapCategory.cls_surjective φ
    exact ⟨_, toMapCategory_map_homotopyClass₂ H⟩

instance : (toMapCategory X Y).Full := ⟨(bijective_toMapCategory_map _ _).2⟩

instance : (toMapCategory X Y).Faithful := ⟨fun h ↦ (bijective_toMapCategory_map _ _).1 h⟩

/-- A natural equivalence of functors gives an isomorphism in the bicategory of quasicategories. -/
lemma exists_iso_toMapCategory_map_eq {f g : X ⟶ Y}
    (γ : MapCategory.of f.hom ≅ MapCategory.of g.hom) :
    ∃ e : f ≅ g, (toMapCategory X Y).map e.hom = γ.hom :=
  ⟨(toMapCategory X Y).preimageIso γ, Functor.map_preimage _ _⟩

/-- The 2-morphism represented by a homotopy is invertible if and only if the class of the homotopy
is an isomorphism. -/
lemma isIso_homotopyClass₂_iff_isIso_cls (H : Homotopy f.hom g.hom) :
    IsIso H.homotopyClass₂ ↔ IsIso (MapCategory.cls H) := by
  rw [← toMapCategory_map_homotopyClass₂]
  exact (isIso_iff_of_reflects_iso _ (toMapCategory X Y)).symm

/-- Left whiskering corresponds to restriction. -/
lemma toMapCategory_map_whiskerLeft (k : Z ⟶ X) (α : f ⟶ g) :
    (toMapCategory Z Y).map (k ◁ α) =
      (MapCategory.pre k.hom Y.obj).map ((toMapCategory X Y).map α) := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  rw [← Homotopy.homotopyClass₂_precomp, toMapCategory_map_homotopyClass₂]
  exact (toMapCategory_map_homotopyClass₂ (f := k ≫ f) (g := k ≫ g) _).trans
    (MapCategory.pre_map_cls _ _).symm

/-- Right whiskering corresponds to composition. -/
lemma toMapCategory_map_whiskerRight (α : f ⟶ g) (k : Y ⟶ Z) :
    (toMapCategory X Z).map (α ▷ k) =
      (MapCategory.post X.obj k.hom).map ((toMapCategory X Y).map α) := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  rw [← Homotopy.homotopyClass₂_postcomp, toMapCategory_map_homotopyClass₂]
  exact (toMapCategory_map_homotopyClass₂ (f := f ≫ k) (g := g ≫ k) _).trans
    (MapCategory.post_map_cls _ _).symm

/-- Squares of 2-morphisms with a whiskered side, in terms of homotopy categories of functors. -/
lemma whiskerLeft_comp_eq_iff {k : Z ⟶ X} {f g : X ⟶ Y} {f' g' : Z ⟶ Y} (t : f ⟶ g) (t' : f' ⟶ g')
    (a : k ≫ f ⟶ f') (b : k ≫ g ⟶ g') : k ◁ t ≫ b = a ≫ t' ↔
      (MapCategory.pre k.hom Y.obj).map ((toMapCategory X Y).map t) ≫ (toMapCategory Z Y).map b =
        (toMapCategory Z Y).map a ≫ (toMapCategory Z Y).map t' := by
  rw [← toMapCategory_map_whiskerLeft]
  exact (bijective_toMapCategory_map _ _).1.eq_iff.symm.trans
    (iff_of_eq (congrArg₂ Eq (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)))

end SSet.QCat

end
