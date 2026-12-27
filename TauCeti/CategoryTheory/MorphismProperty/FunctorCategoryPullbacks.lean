/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Pullbacks along pointwise classes of natural transformations

If pullbacks along the morphisms of a class `W` exist in `C`, then pullbacks along the natural
transformations whose components lie in `W` exist in `J ⥤ C` and are computed pointwise.
The class of these transformations is stable under base change if `W` is.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C] {W : MorphismProperty C} [W.HasPullbacks]
  {J : Type*} [Category* J] {X Y S : J ⥤ C} {f : X ⟶ S}

private lemma hasLimit_flip (hf : W.functorCategory J f) (g : Y ⟶ S) (j : J) :
    HasLimit ((cospan f g).flip.obj j) := by
  have : HasLimit (cospan (((evaluation J C).obj j).map f) (((evaluation J C).obj j).map g)) :=
    W.hasPullback (g.app j) (hf j)
  exact hasLimit_of_iso (cospanCompIso ((evaluation J C).obj j) f g).symm

instance : (W.functorCategory J).HasPullbacks where
  hasPullback g hf := by
    have := hasLimit_flip hf g
    infer_instance

/-- A pullback along a pointwise member of `W` is a pullback at each object. -/
lemma isPullback_app (hf : W.functorCategory J f) {g : Y ⟶ S} {P : J ⥤ C} {a : P ⟶ X}
    {b : P ⟶ Y} (sq : IsPullback a b f g) (j : J) :
    IsPullback (a.app j) (b.app j) (f.app j) (g.app j) := by
  have := hasLimit_flip hf g
  exact sq.map ((evaluation J C).obj j)

instance [W.IsStableUnderBaseChange] : (W.functorCategory J).IsStableUnderBaseChange where
  of_isPullback sq hf j := W.of_isPullback (isPullback_app hf sq j) (hf j)

end CategoryTheory.MorphismProperty
