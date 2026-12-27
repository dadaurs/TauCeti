/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Stability under base change against a class of morphisms

If a class `P` of morphisms is stable under base change along the morphisms of a class
containing the isomorphisms, then `P` respects isomorphisms.
-/

public section

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C] (P Q : MorphismProperty C)

/-- A class stable under base change against a class containing the isomorphisms respects
isomorphisms. -/
lemma respectsIso_of_isStableUnderBaseChangeAgainst [P.IsStableUnderBaseChangeAgainst Q]
    [Q.ContainsIdentities] [Q.RespectsIso] : P.RespectsIso := by
  have h {X Y : C} (e : X ⟶ Y) [IsIso e] : P.IsStableUnderBaseChangeAlong e :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong (P' := Q) e (of_isIso Q e)
  refine RespectsIso.mk _ ?_ ?_
  · intro X Y Z e f hf
    have := h (𝟙 Z)
    exact IsStableUnderBaseChangeAlong.of_isPullback
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩ :
        IsPullback e.hom (e.hom ≫ f) f (𝟙 _)) hf
  · intro X Y Z e f hf
    have := h e.inv
    exact IsStableUnderBaseChangeAlong.of_isPullback
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 _) (f ≫ e.hom) f e.inv) hf

end CategoryTheory.MorphismProperty
