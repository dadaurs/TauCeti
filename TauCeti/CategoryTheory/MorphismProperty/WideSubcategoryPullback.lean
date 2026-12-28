/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Pullbacks in wide subcategories

Let `W` be a class of morphisms of `C` which contains the identities, is stable under composition,
and contains `f` whenever it contains `g` and `f ≫ g`. A square of morphisms of `W` which is a
pullback square in `C` is also one in the wide subcategory defined by `W`. Conversely, let `E` be
a subclass of `W` which has pullbacks in `C` and is stable under base change. Then the wide
subcategory has pullbacks along `E`, and they are computed in `C`.

## Main declarations

* `CategoryTheory.WideSubcategory.isPullback_of_isPullback_hom`: pullback squares of `C` with
  sides in `W` are pullback squares of the wide subcategory.
* `CategoryTheory.WideSubcategory.isPullback_hom`: the converse for squares with one side in `E`.
-/

public section

universe v u

namespace CategoryTheory

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  [W.HasOfPostcompProperty W]

namespace WideSubcategory

/-- A square in a wide subcategory which is a pullback square in the ambient category is a
pullback square. -/
lemma isPullback_of_isPullback_hom {P X Y Z : WideSubcategory W} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback fst snd f g := by
  refine ⟨⟨WideSubcategory.hom_ext _ h.w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
    ⟨h.lift s.fst.hom s.snd.hom (congrArg InducedWideCategory.Hom.hom s.condition), ?_⟩)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine W.of_postcomp _ fst.hom fst.property ?_
    rw [h.lift_fst]
    exact s.fst.property
  · exact WideSubcategory.hom_ext _ (h.lift_fst _ _ _)
  · exact WideSubcategory.hom_ext _ (h.lift_snd _ _ _)
  · refine WideSubcategory.hom_ext _ (h.hom_ext ?_ ?_)
    · exact (congrArg InducedWideCategory.Hom.hom h₁).trans (h.lift_fst _ _ _).symm
    · exact (congrArg InducedWideCategory.Hom.hom h₂).trans (h.lift_snd _ _ _).symm

variable {E : MorphismProperty C} [E.HasPullbacks] [E.IsStableUnderBaseChange]

/-- In a wide subcategory a morphism whose underlying morphism lies in `E` has pullbacks computed
in the ambient category. -/
private lemma exists_isPullback_hom (hE : E ≤ W) {X Y Z : WideSubcategory W} (f : X ⟶ Z)
    (g : Y ⟶ Z) (hg : E g.hom) :
    ∃ (P : WideSubcategory W) (fst : P ⟶ X) (snd : P ⟶ Y),
      IsPullback fst.hom snd.hom f.hom g.hom := by
  have := HasPullbacks.hasPullback f.hom hg
  have sq := (IsPullback.of_hasPullback g.hom f.hom).flip
  have h₁ : W (pullback.snd g.hom f.hom) := hE _ (E.of_isPullback sq.flip hg)
  have h₂ : W (pullback.fst g.hom f.hom) := by
    refine W.of_postcomp _ g.hom g.property ?_
    rw [← sq.w]
    exact W.comp_mem _ _ h₁ f.property
  exact ⟨⟨pullback g.hom f.hom⟩, ⟨_, h₁⟩, ⟨_, h₂⟩, sq⟩

/-- A pullback square in a wide subcategory with one side in `E` is a pullback square in the
ambient category. -/
lemma isPullback_hom (hE : E ≤ W) {P X Y Z : WideSubcategory W} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (hg : E g.hom) :
    IsPullback fst.hom snd.hom f.hom g.hom := by
  obtain ⟨P', fst', snd', h'⟩ := exists_isPullback_hom hE f g hg
  let e := h.isoIsPullback _ _ (isPullback_of_isPullback_hom h')
  refine h'.of_iso ((wideSubcategoryInclusion W).mapIso e.symm) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · have : e.inv ≫ fst = fst' := h.isoIsPullback_inv_fst _ _ _
    exact (Category.comp_id _).trans (congrArg InducedWideCategory.Hom.hom this).symm
  · have : e.inv ≫ snd = snd' := h.isoIsPullback_inv_snd _ _ _
    exact (Category.comp_id _).trans (congrArg InducedWideCategory.Hom.hom this).symm

/-- The class of morphisms of a wide subcategory whose underlying morphism lies in `E` has
pullbacks. -/
lemma hasPullbacks_inverseImage (hE : E ≤ W) :
    (E.inverseImage (wideSubcategoryInclusion W)).HasPullbacks where
  hasPullback {X Y S f} g hf := by
    obtain ⟨P, fst, snd, h⟩ := exists_isPullback_hom hE g f hf
    exact (isPullback_of_isPullback_hom h).flip.hasPullback

/-- A class of morphisms which is stable under base change along `E` remains so in a wide
subcategory containing `E`. -/
lemma isStableUnderBaseChangeAgainst_inverseImage (hE : E ≤ W) (F : MorphismProperty C)
    [F.IsStableUnderBaseChangeAgainst E] :
    (F.inverseImage (wideSubcategoryInclusion W)).IsStableUnderBaseChangeAgainst
      (E.inverseImage (wideSubcategoryInclusion W)) where
  isStableUnderBaseChangeAlong _ _ f hf :=
    have : F.IsStableUnderBaseChangeAlong f.hom :=
      IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong f.hom hf
    ⟨fun sq hg ↦ IsStableUnderBaseChangeAlong.of_isPullback (P := F) (f := f.hom)
      (isPullback_hom hE sq hf) hg⟩

/-- A subclass of `E` which is stable under base change remains so in a wide subcategory
containing `E`. -/
lemma isStableUnderBaseChange_inverseImage (hE : E ≤ W) (F : MorphismProperty C) (hF : F ≤ E)
    [F.IsStableUnderBaseChange] :
    (F.inverseImage (wideSubcategoryInclusion W)).IsStableUnderBaseChange where
  of_isPullback sq hg := F.of_isPullback (isPullback_hom hE sq.flip (hF _ hg)).flip hg

end WideSubcategory

end CategoryTheory
