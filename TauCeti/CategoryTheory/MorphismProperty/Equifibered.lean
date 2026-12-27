/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.FunctorCategoryPullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Equifibered transformations with components in a class of morphisms

For a class `W` of morphisms of `C` we consider the natural transformations between functors
`J ⥤ C` whose components lie in `W` and whose naturality squares are pullback squares. This class
inherits composition, cancellation and stability under base change from `W`.

Suppose that `J` has a terminal object `t` and that `C` has pullbacks. An equifibered
transformation is then determined by its component at `t`: a factorization of this component as a
morphism of `E₂` followed by one of `E₁` extends to a factorization of the whole transformation
into equifibered transformations with components in `E₂` and `E₁`.

## Main declarations

* `CategoryTheory.MorphismProperty.equifibered W J`: the class of equifibered transformations with
  components in `W`.
* `CategoryTheory.MorphismProperty.equifibered.exists_factorization`: factorizations extend from
  the terminal object.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type*} [Category* C]

/-- The class of natural transformations of functors `J ⥤ C` whose components lie in `W` and whose
naturality squares are pullback squares. -/
@[expose]
def equifibered (W : MorphismProperty C) (J : Type*) [Category* J] : MorphismProperty (J ⥤ C) :=
  NatTrans.Equifibered ⊓ W.functorCategory J

variable {W : MorphismProperty C} {J : Type*} [Category* J]

lemma equifibered_iff {F G : J ⥤ C} (α : F ⟶ G) :
    W.equifibered J α ↔ (∀ ⦃i j : J⦄ (f : i ⟶ j),
      IsPullback (F.map f) (α.app i) (α.app j) (G.map f)) ∧ ∀ j, W (α.app j) := Iff.rfl

lemma equifibered_mono {W W' : MorphismProperty C} (h : W ≤ W') :
    W.equifibered J ≤ W'.equifibered J := fun _ _ _ hα ↦ ⟨hα.1, fun j ↦ h _ (hα.2 j)⟩

lemma equifibered_inf (W W' : MorphismProperty C) :
    (W ⊓ W').equifibered J = W.equifibered J ⊓ W'.equifibered J := by
  ext F G α
  exact ⟨fun h ↦ ⟨⟨h.1, fun j ↦ (h.2 j).1⟩, h.1, fun j ↦ (h.2 j).2⟩,
    fun h ↦ ⟨h.1.1, fun j ↦ ⟨h.1.2 j, h.2.2 j⟩⟩⟩

instance [W.IsMultiplicative] : (W.equifibered J).IsMultiplicative where
  id_mem F := ⟨id_mem _ F, fun _ ↦ W.id_mem _⟩
  comp_mem _ _ hα hβ := ⟨comp_mem _ _ _ hα.1 hβ.1, fun j ↦ W.comp_mem _ _ (hα.2 j) (hβ.2 j)⟩

instance [W.ContainsIdentities] : (W.equifibered J).ContainsIdentities where
  id_mem F := ⟨id_mem _ F, fun _ ↦ W.id_mem _⟩

/-- If the composite with an equifibered transformation is equifibered, then so is the first
factor. -/
lemma equifibered_of_comp {F G H : J ⥤ C} {α : F ⟶ G} {β : G ⟶ H}
    (hβ : NatTrans.Equifibered β) (h : NatTrans.Equifibered (α ≫ β)) :
    NatTrans.Equifibered α :=
  fun _ _ f ↦ .of_bot (h f) (α.naturality f) (hβ f)

instance {W' : MorphismProperty C} [W.HasOfPostcompProperty W'] :
    (W.equifibered J).HasOfPostcompProperty (W'.equifibered J) where
  of_postcomp _ _ hβ h :=
    ⟨equifibered_of_comp hβ.1 h.1, fun j ↦ W.of_postcomp _ _ (hβ.2 j) (h.2 j)⟩

/-- Equifibered transformations satisfy the cancellation property whenever their components do. -/
lemma equifibered_comp_iff
    (h : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), W p → (W (q ≫ p) ↔ W q))
    {F G H : J ⥤ C} (α : F ⟶ G) (β : G ⟶ H) (hβ : W.equifibered J β) :
    W.equifibered J (α ≫ β) ↔ W.equifibered J α :=
  ⟨fun hα ↦ ⟨equifibered_of_comp hβ.1 hα.1, fun j ↦ (h _ _ (hβ.2 j)).mp (hα.2 j)⟩,
    fun hα ↦ ⟨hα.1.comp hβ.1, fun j ↦ (h _ _ (hβ.2 j)).mpr (hα.2 j)⟩⟩

variable [HasPullbacks C]

instance : (W.equifibered J).HasPullbacks where

/-- The base change of an equifibered transformation is equifibered. -/
lemma equifibered_of_isPullback {F G F' G' : J ⥤ C} {a : F' ⟶ F} {α' : F' ⟶ G'}
    {α : F ⟶ G} {b : G' ⟶ G} (sq : IsPullback a α' α b) (hα : NatTrans.Equifibered α) :
    NatTrans.Equifibered α' := fun i j f ↦ by
  have h (k : J) := sq.map ((evaluation J C).obj k)
  refine .of_right (h₁₂ := a.app j) (h₂₂ := b.app j) (v₁₃ := α.app j) ?_ (α'.naturality f) ?_
  · have := (h i).paste_horiz (hα f)
    simpa using! this
  · exact h j

instance [W.IsStableUnderBaseChange] : (W.equifibered J).IsStableUnderBaseChange where
  of_isPullback sq hα := ⟨equifibered_of_isPullback sq hα.1,
    fun j ↦ W.of_isPullback (sq.map ((evaluation J C).obj j)) (hα.2 j)⟩

/-- **Factorizations extend from the terminal object.** If the component of an equifibered
transformation at the terminal object of `J` factors as a morphism of `E₂` followed by one of
`E₁`, then the transformation factors as an equifibered transformation with components in `E₂`
followed by one with components in `E₁`. -/
lemma equifibered.exists_factorization {E₁ E₂ : MorphismProperty C}
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange] {t : J} (ht : IsTerminal t)
    {F G : J ⥤ C} {α : F ⟶ G} (hα : NatTrans.Equifibered α) {Z : C} (q : F.obj t ⟶ Z)
    (p : Z ⟶ G.obj t) (hq : E₂ q) (hp : E₁ p) (h : q ≫ p = α.app t) :
    ∃ (H : J ⥤ C) (β : F ⟶ H) (γ : H ⟶ G),
      E₂.equifibered J β ∧ E₁.equifibered J γ ∧ β ≫ γ = α := by
  let c (F : J ⥤ C) : F ⟶ (Functor.const J).obj (F.obj t) :=
    { app j := F.map (ht.from j)
      naturality i j f := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, ← F.map_comp]
        rw [ht.hom_ext (f ≫ ht.from j) (ht.from i)] }
  let p' : (Functor.const J).obj Z ⟶ (Functor.const J).obj (G.obj t) := (Functor.const J).map p
  have hp' : E₁.equifibered J p' := ⟨fun _ _ _ ↦ IsPullback.id_horiz p, fun _ ↦ hp⟩
  have sq := IsPullback.of_hasPullback p' (c G)
  have hγ : E₁.equifibered J (pullback.snd p' (c G)) := MorphismProperty.of_isPullback sq hp'
  let β : F ⟶ pullback p' (c G) := pullback.lift (c F ≫ (Functor.const J).map q) α (by
    ext j
    simp [p', c, h])
  have hβ : β ≫ pullback.snd p' (c G) = α := pullback.lift_snd _ _ _
  have hβ₁ : β ≫ pullback.fst p' (c G) = c F ≫ (Functor.const J).map q := pullback.lift_fst _ _ _
  have hβe : NatTrans.Equifibered β := equifibered_of_comp hγ.1 (hβ ▸ hα)
  refine ⟨_, β, _, ⟨hβe, fun j ↦ ?_⟩, hγ, hβ⟩
  -- The component of the first projection at `t` is an isomorphism, so `β` is `q` at `t`.
  have sqt := sq.map ((evaluation J C).obj t)
  have : IsIso (((evaluation J C).obj t).map (c G)) := by
    change IsIso (G.map (ht.from t))
    rw [ht.hom_ext (ht.from t) (𝟙 t), G.map_id]
    infer_instance
  have hi : IsIso ((pullback.fst p' (c G)).app t) := sqt.isIso_fst_of_isIso
  have ht' : β.app t ≫ (pullback.fst p' (c G)).app t = q := by
    rw [← NatTrans.comp_app, hβ₁]
    simp [c]
  have hβt : E₂ (β.app t) :=
    (E₂.cancel_right_of_respectsIso (β.app t) ((pullback.fst p' (c G)).app t)).mp (ht' ▸ hq)
  exact E₂.of_isPullback (hβe (ht.from j)) hβt

end CategoryTheory.MorphismProperty
