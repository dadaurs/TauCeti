/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Cocones as functors on a category with an added terminal object

A cocone on a functor `F : C ⥤ D` is the same as an extension of `F` to the category
`WithTerminal C`.

## Main definitions

* `CategoryTheory.WithTerminal.toCocone`: the cocone given by a functor on `WithTerminal C`.
* `CategoryTheory.WithTerminal.ofCocone`: the functor on `WithTerminal C` given by a cocone.
* `CategoryTheory.WithTerminal.ofIsPushout`: the functor given by a pushout square.

## Main results

* `CategoryTheory.WithTerminal.isPushout_of_isColimit_toCocone`: pushout squares as colimit
  cocones on the shape of spans.
-/

@[expose] public section

universe w

namespace CategoryTheory.WithTerminal

open Limits

variable {C D : Type*} [Category* C] [Category* D]

/-- The cocone on the restriction to `C` of a functor on `WithTerminal C`. -/
@[simps]
def toCocone (F : WithTerminal C ⥤ D) : Cocone (incl ⋙ F) where
  pt := F.obj star
  ι :=
    { app X := F.map (homFrom X)
      naturality X Y f := by
        refine (F.map_comp _ _).symm.trans ?_
        exact (F.congr_map (starTerminal.hom_ext _ _)).trans (Category.comp_id _).symm }

/-- The functor on `WithTerminal C` given by a cocone. -/
def ofCocone {F : C ⥤ D} (c : Cocone F) : WithTerminal C ⥤ D :=
  lift F c.ι.app fun _ _ f ↦ c.w f

/-- The cocone given by `ofCocone c` is a colimit cocone if `c` is. -/
def isColimitToCoconeOfCocone {F : C ⥤ D} {c : Cocone F} (hc : IsColimit c) :
    IsColimit (toCocone (ofCocone c)) :=
  hc

/-- A colimit cocone on the shape of spans is a pushout square. -/
lemma isPushout_of_isColimit_toCocone {H : WithTerminal (WidePushoutShape (ULift.{w} Bool)) ⥤ D}
    (hH : IsColimit (toCocone H)) :
    IsPushout (H.map (incl.map (WidePushoutShape.Hom.init (J := ULift.{w} Bool) ⟨true⟩)))
      (H.map (incl.map (WidePushoutShape.Hom.init (J := ULift.{w} Bool) ⟨false⟩)))
      (H.map (homFrom (show WidePushoutShape (ULift.{w} Bool) from some ⟨true⟩)))
      (H.map (homFrom (show WidePushoutShape (ULift.{w} Bool) from some ⟨false⟩))) := by
  have w (k : ULift.{w} Bool) := (toCocone H).w (WidePushoutShape.Hom.init k)
  let c {X : D} (a : ∀ k : ULift.{w} Bool, (incl ⋙ H).obj (some k) ⟶ X)
      (h : (incl ⋙ H).map (WidePushoutShape.Hom.init ⟨true⟩) ≫ a ⟨true⟩ =
        (incl ⋙ H).map (WidePushoutShape.Hom.init ⟨false⟩) ≫ a ⟨false⟩) : Cocone (incl ⋙ H) :=
    WidePushoutShape.mkCocone ((incl ⋙ H).map (WidePushoutShape.Hom.init ⟨true⟩) ≫ a ⟨true⟩) a
      (by rintro ⟨_ | _⟩; exacts [h.symm, rfl])
  let c' (s : PushoutCocone
      (H.map (incl.map (WidePushoutShape.Hom.init (J := ULift.{w} Bool) ⟨true⟩)))
      (H.map (incl.map (WidePushoutShape.Hom.init (J := ULift.{w} Bool) ⟨false⟩)))) :=
    c (fun k ↦ match k with
      | ⟨true⟩ => s.inl
      | ⟨false⟩ => s.inr) s.condition
  refine ⟨⟨(w _).trans (w _).symm⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ hH.desc (c' s)) (fun s ↦ hH.fac _ _) (fun s ↦ hH.fac _ _)
    fun s m h₁ h₂ ↦ hH.hom_ext ?_⟩⟩
  have h (k : ULift.{w} Bool) : (toCocone H).ι.app (some k) ≫ m =
      (toCocone H).ι.app (some k) ≫ hH.desc (c' s) := by
    obtain ⟨_ | _⟩ := k
    · exact h₂.trans (hH.fac (c' s) (some ⟨false⟩)).symm
    · exact h₁.trans (hH.fac (c' s) (some ⟨true⟩)).symm
  rintro (_ | k)
  · refine (congrArg (· ≫ m) (w ⟨true⟩).symm).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (h ⟨true⟩)).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ _) (w ⟨true⟩)
  · exact h k

/-- The functor on the cocones on spans given by a pushout square. -/
def ofIsPushout {A B B' P : D} {t : A ⟶ B} {l : A ⟶ B'} {r : B ⟶ P} {b : B' ⟶ P}
    (h : IsPushout t l r b) : WithTerminal (WidePushoutShape (ULift.{w} Bool)) ⥤ D :=
  ofCocone (F := WidePushoutShape.wideSpan A (fun k ↦ match k with
      | ⟨true⟩ => B
      | ⟨false⟩ => B') (fun k ↦ match k with
      | ⟨true⟩ => t
      | ⟨false⟩ => l))
    (WidePushoutShape.mkCocone (t ≫ r) (fun k ↦ match k with
      | ⟨true⟩ => r
      | ⟨false⟩ => b) (by rintro ⟨_ | _⟩; exacts [h.w.symm, rfl]))

/-- A pushout square gives a colimit cocone on the shape of spans. -/
noncomputable def isColimitToCoconeOfIsPushout {A B B' P : D} {t : A ⟶ B} {l : A ⟶ B'}
    {r : B ⟶ P} {b : B' ⟶ P} (h : IsPushout t l r b) :
    IsColimit (toCocone (ofIsPushout.{w} h)) := by
  refine isColimitToCoconeOfCocone ?_
  have w (s : Cocone (WidePushoutShape.wideSpan A (fun k : ULift.{w} Bool ↦ match k with
      | ⟨true⟩ => B
      | ⟨false⟩ => B') (fun k ↦ match k with
      | ⟨true⟩ => t
      | ⟨false⟩ => l))) (k : ULift.{w} Bool) := s.w (WidePushoutShape.Hom.init k)
  exact
    { desc s := h.desc (s.ι.app (some ⟨true⟩)) (s.ι.app (some ⟨false⟩))
        ((w s ⟨true⟩).trans (w s ⟨false⟩).symm)
      fac s j := by
        rcases j with _ | ⟨_ | _⟩
        · exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (h.inl_desc _ _ _)).trans
            (w s ⟨true⟩))
        · exact h.inr_desc _ _ _
        · exact h.inl_desc _ _ _
      uniq s m hm := h.hom_ext ((hm (some ⟨true⟩)).trans (h.inl_desc _ _ _).symm)
        ((hm (some ⟨false⟩)).trans (h.inr_desc _ _ _).symm) }

end CategoryTheory.WithTerminal
