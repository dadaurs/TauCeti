/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Relative morphism properties from pullbacks along the given class

For a class `P` of morphisms admitting pullbacks in `C` and a fully faithful functor `F : C ⥤ D`
preserving these pullbacks, morphisms of `P` are carried into the relative class `P.relative F`.
If `P` satisfies the cancellation property `q ≫ p ∈ P ↔ q ∈ P` for `p ∈ P`, so does
the relative class. No other pullbacks in `C` are needed.
-/

public section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MorphismProperty

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  [F.Faithful] [F.Full] [PreservesLimitsOfShape WalkingCospan F]
  {P : MorphismProperty C} [P.HasPullbacks] [P.IsStableUnderBaseChange]

/-- A morphism of `P` is carried to a relatively representable morphism whose representing
morphisms lie in `P`, as soon as the pullbacks of the morphisms of `P` exist. -/
lemma relative_map_of_hasPullbacks {a b : C} {f : a ⟶ b} (hf : P f) :
    P.relative F (F.map f) := by
  refine relative.of_exists fun Y g ↦ ?_
  obtain ⟨g, rfl⟩ := F.map_surjective g
  have := P.hasPullback g hf
  exact ⟨_, _, _, (IsPullback.of_hasPullback f g).map F, P.pullback_snd _ _ hf⟩

/-- Cancellation for the relative class. The graph of `q` is a pullback of the section of
the second projection, so only pullbacks along morphisms of `P` occur. -/
lemma relative_cancel (h : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), P p → (P (q ≫ p) ↔ P q))
    {X Y Z : D} (q : X ⟶ Y) (p : Y ⟶ Z) (hp : P.relative F p) :
    P.relative F (q ≫ p) ↔ P.relative F q := by
  have : P.IsStableUnderComposition := ⟨fun q p hq hp ↦ (h q p hp).mpr hq⟩
  refine ⟨fun hqp ↦ relative.of_exists fun a g ↦ ?_, fun hq ↦ comp_mem _ _ _ hq hp⟩
  let k := g ≫ p
  let s := hp.rep.lift (g := k) g (𝟙 a) (by rw [F.map_id, Category.id_comp])
  let l := hp.rep.lift (g := k) (hqp.rep.fst k ≫ q) (hqp.rep.snd k)
    (by rw [Category.assoc, hqp.rep.w])
  have hl : P l := (h l _ (hp.property_snd k)).mp (by
    rw [hp.rep.lift_snd]
    exact hqp.property_snd k)
  have := P.hasPullback s hl
  have sq : IsPullback (hqp.rep.fst k) (F.map l) q (hp.rep.fst k) := by
    refine IsPullback.of_bot ?_ (hp.rep.lift_fst _ _ _).symm (hp.rep.isPullback k)
    rw [← F.map_comp, hp.rep.lift_snd]
    exact hqp.rep.isPullback k
  have e := ((IsPullback.of_hasPullback l s).map F).paste_horiz sq
  rw [hp.rep.lift_fst] at e
  exact ⟨_, _, _, e, P.pullback_snd _ _ hl⟩

end CategoryTheory.MorphismProperty
