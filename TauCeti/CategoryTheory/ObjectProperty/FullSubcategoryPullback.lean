/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Pullbacks in full subcategories

Let `E` be a class of morphisms of `C` which has pullbacks and is stable under base change, and
let `P` be a property of objects which is inherited by the source of a morphism of `E` from its
target. Then the full subcategory defined by `P` has pullbacks along `E`, and they are computed in
`C`.

## Main declarations

* `CategoryTheory.ObjectProperty.isPullback_hom_of_mem`: pullback squares of the full subcategory
  with one side in `E` are pullback squares of `C`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MorphismProperty

variable {C : Type*} [Category* C] {P : ObjectProperty C}

/-- A square in a full subcategory which is a pullback square in the ambient category is a
pullback square. -/
lemma isPullback_of_isPullback_hom {A X Y Z : P.FullSubcategory} {fst : A ⟶ X} {snd : A ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback fst snd f g :=
  .of_map_of_faithful P.ι h

variable {E : MorphismProperty C} [E.HasPullbacks] [E.IsStableUnderBaseChange]

private lemma exists_isPullback_hom (hP : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), E p → P Y → P X)
    {X Y Z : P.FullSubcategory} (f : X ⟶ Z) (g : Y ⟶ Z) (hg : E g.hom) :
    ∃ (A : P.FullSubcategory) (fst : A ⟶ X) (snd : A ⟶ Y),
      IsPullback fst.hom snd.hom f.hom g.hom := by
  have := HasPullbacks.hasPullback f.hom hg
  have sq := (IsPullback.of_hasPullback g.hom f.hom).flip
  exact ⟨⟨_, hP _ (E.of_isPullback sq.flip hg) X.property⟩, homMk _, homMk _, sq⟩

/-- A pullback square in a full subcategory with one side in `E` is a pullback square in the
ambient category. -/
lemma isPullback_hom_of_mem (hP : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), E p → P Y → P X)
    {A X Y Z : P.FullSubcategory} {fst : A ⟶ X} {snd : A ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hg : E g.hom) :
    IsPullback fst.hom snd.hom f.hom g.hom := by
  obtain ⟨A', fst', snd', h'⟩ := exists_isPullback_hom hP f g hg
  let e := h.isoIsPullback _ _ (isPullback_of_isPullback_hom h')
  refine h'.of_iso (P.ι.mapIso e.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    (by simp) (by simp)
  · have : e.inv ≫ fst = fst' := h.isoIsPullback_inv_fst _ _ _
    exact (Category.comp_id _).trans (congrArg InducedCategory.Hom.hom this).symm
  · have : e.inv ≫ snd = snd' := h.isoIsPullback_inv_snd _ _ _
    exact (Category.comp_id _).trans (congrArg InducedCategory.Hom.hom this).symm

/-- The class of morphisms of a full subcategory which lie in `E` has pullbacks. -/
lemma hasPullbacks_inverseImage (hP : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), E p → P Y → P X) :
    (E.inverseImage P.ι).HasPullbacks where
  hasPullback {X Y S f} g hf := by
    obtain ⟨A, fst, snd, h⟩ := exists_isPullback_hom hP g f hf
    exact (isPullback_of_isPullback_hom h).flip.hasPullback

/-- A class of morphisms which is stable under base change along `E` remains so in a full
subcategory which is closed under pullbacks along `E`. -/
lemma isStableUnderBaseChangeAgainst_inverseImage
    (hP : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), E p → P Y → P X) (F : MorphismProperty C)
    [F.IsStableUnderBaseChangeAgainst E] :
    (F.inverseImage P.ι).IsStableUnderBaseChangeAgainst (E.inverseImage P.ι) where
  isStableUnderBaseChangeAlong _ _ f hf :=
    have : F.IsStableUnderBaseChangeAlong f.hom :=
      IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong f.hom hf
    ⟨fun sq hg ↦ IsStableUnderBaseChangeAlong.of_isPullback (P := F) (f := f.hom)
      (isPullback_hom_of_mem hP sq hf) hg⟩

/-- A subclass of `E` which is stable under base change remains so in a full subcategory which is
closed under pullbacks along `E`. -/
lemma isStableUnderBaseChange_inverseImage
    (hP : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), E p → P Y → P X) (F : MorphismProperty C) (hF : F ≤ E)
    [F.IsStableUnderBaseChange] : (F.inverseImage P.ι).IsStableUnderBaseChange where
  of_isPullback sq hg :=
    F.of_isPullback (isPullback_hom_of_mem hP sq.flip (hF _ hg)).flip hg

end CategoryTheory.ObjectProperty
