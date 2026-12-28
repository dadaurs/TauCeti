/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import TauCeti.CategoryTheory.TowerSection.RelativeBaseChange

/-!
# The morphism property of relative insertion

With the pushout hypotheses uniform in the base section, the relative essential images
define increasing classes of arrows. We package their stability properties using
`MorphismProperty`. The intended application is the ordinary categorical analogue of
Scholze, *Geometry and Higher Category Theory*, Proposition 6.6.
-/

@[expose] public section

universe v w u t

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {L : ∀ n, C n ⥤ C (n + 1)} (adj : ∀ n, L n ⊣ R n)
  [∀ n, HasPushouts (C (n + 1))] [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  [∀ n (Y : C (n + 1)) (Z : Under ((R n).obj Y)),
    PreservesColimit (span ((L n).map Z.hom) ((adj n).counit.app Y)) (R n)]

/-- Arrows obtained by relative insertion at level `k`. -/
def relativeImage (k : ℕ) : MorphismProperty (TowerSection R) :=
  fun A _ f ↦ (A.relativeInsertAt adj k).essImage (Under.mk f)

lemma relativeImage_mono : Monotone (relativeImage adj) :=
  fun _ _ h A _ f hf ↦ A.essImage_relativeInsertAt_mono adj h (Under.mk f) hf

instance (k : ℕ) : (relativeImage adj k).IsMultiplicative where
  id_mem _ := mem_essImage_relativeInsertAt_of_isIso adj _ _
  comp_mem f g hf := (mem_essImage_relativeInsertAt_comp_iff adj f g k hf).mpr

instance (k : ℕ) : (relativeImage adj k).HasOfPrecompProperty (relativeImage adj k) where
  of_precomp f g hf := (mem_essImage_relativeInsertAt_comp_iff adj f g k hf).mp

instance (k : ℕ) [HasPushouts (C k)] (A B : TowerSection R) (f : A ⟶ B) :
    (relativeImage adj k).HasPushoutsAlong f where
  hasPushout g hg := hasPushout_of_mem_essImage_relativeInsertAt adj (k := k) (f := g) hg

instance (k : ℕ) [HasPushouts (C k)] : (relativeImage adj k).IsStableUnderCobaseChange where
  of_isPushout h hf := mem_essImage_relativeInsertAt_of_isPushout adj (k := k) hf h.flip

instance (k : ℕ) (A : TowerSection R) (J : Type t) [Category.{w} J]
    [HasColimitsOfShape J (Under (A.obj k))] :
    ((relativeImage adj k).underObj (X := A)).IsClosedUnderColimitsOfShape J := by
  have : (A.relativeInsertAt adj k).IsLeftAdjoint := ⟨_, ⟨A.relativeInsertAtAdjunction adj k⟩⟩
  exact inferInstanceAs ((A.relativeInsertAt adj k).essImage.IsClosedUnderColimitsOfShape J)

end CategoryTheory.TowerSection
