/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.WeakCategoricalEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.SubcategoryGluing
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Equifibered

/-!
# Gluing two directions in categories of cartesian multigrids

Let `C` be a category and `E k` classes of morphisms of `C` indexed by a set of directions. The
cartesian multigrids of a fixed size form a category, whose morphisms are the natural
transformations with components in a class `E₀` and pullback squares as naturality squares. Two
classes `E₁` and `E₂` contained in `E₀` give two classes of morphisms of this category.

If `E₁` and `E₂` are admissible and every morphism of `E₀` factors as a morphism of `E₂` followed
by one of `E₁`, then the same holds in the category of cartesian multigrids: a transformation is
determined by its component at the largest multi-index, and so are its factorizations. Hence the
gluing theorem for two directions applies to it.

## Main declarations

* `TauCeti.CartesianMultigridCat E₀ E L n`: the category of cartesian multigrids.
* `TauCeti.CartesianMultigridCat.weakCategoricalEquivalences_cartesianNerveToNerve`: the gluing
  theorem for two directions in this category.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorem 0.1.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u v

namespace TauCeti

variable {C : Type u} [Category.{v} C] {κ : Type} {L : Set κ} {n m : ℕ}

/-- If `E k` is stable under base change along `E₁`, then the source of a natural transformation
with components in `E₁` and pullback squares as naturality squares is a cartesian multigrid
whenever its target is. -/
lemma IsCartesianMultigrid.of_equifibered {E : κ → MorphismProperty C} {E₁ : MorphismProperty C}
    [∀ k, (E k).IsStableUnderBaseChangeAgainst E₁] {F G : MultiIndex L n ⥤ C} (α : F ⟶ G)
    (hα : E₁.equifibered _ α) (hG : IsCartesianMultigrid E G) : IsCartesianMultigrid E F where
  mem k x y h hxy :=
    have : (E k).IsStableUnderBaseChangeAlong (α.app y) :=
      IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _ (hα.2 y)
    IsStableUnderBaseChangeAlong.of_isPullback (f := α.app y) (hα.1 (homOfLE h)).flip
      (hG.mem k h hxy)
  isPullback i j hij w x y z hwx hwy hxz hyz h₁ h₂ h₃ h₄ := by
    refine .of_right (h₁₂ := α.app x) (h₂₂ := α.app z) (v₁₃ := G.map (homOfLE hxz)) ?_ ?_
      (hα.1 (homOfLE hxz)).flip
    · rw [α.naturality, α.naturality]
      exact (hα.1 (homOfLE hwy)).flip.paste_horiz (hG.isPullback hij hwx hwy hxz hyz h₁ h₂ h₃ h₄)
    · rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (Subsingleton.elim _ _)

/-- The category of cartesian multigrids of size `n` for the classes `E k`. Its morphisms are the
natural transformations with components in `E₀` whose naturality squares are pullback squares. -/
abbrev CartesianMultigridCat (E₀ : MorphismProperty C) [E₀.IsMultiplicative]
    (E : κ → MorphismProperty C) (L : Set κ)
    (n : ℕ) : Type (max u v) :=
  WideSubcategory ((E₀.equifibered (MultiIndex L n)).inverseImage
    (ObjectProperty.ι fun F : MultiIndex L n ⥤ C ↦ IsCartesianMultigrid E F))

namespace CartesianMultigridCat

/-- The class of morphisms of cartesian multigrids with components in `E₁`. -/
abbrev components (E₀ : MorphismProperty C) [E₀.IsMultiplicative] (E : κ → MorphismProperty C)
    (L : Set κ) (n : ℕ) (E₁ : MorphismProperty C) :
    MorphismProperty (CartesianMultigridCat E₀ E L n) :=
  ((E₁.equifibered (MultiIndex L n)).inverseImage (ObjectProperty.ι _)).inverseImage
    (wideSubcategoryInclusion _)

variable {E₀ : MorphismProperty C} [E₀.IsMultiplicative] {E : κ → MorphismProperty C}

/-- **Gluing two directions in categories of cartesian multigrids.** If `E₁` and `E₂` are
admissible subclasses of `E₀` such that every morphism of `E₀` is a morphism of `E₂` followed by
one of `E₁`, and the classes `E k` are stable under base change along `E₁`, then the map from the
cartesian nerve to the nerve is a weak categorical equivalence for the category of cartesian
multigrids. -/
theorem weakCategoricalEquivalences_cartesianNerveToNerve [HasPullbacks C]
    [E₀.HasOfPostcompProperty E₀] {E₁ E₂ : MorphismProperty C} [E₁.ContainsIdentities]
    [E₂.ContainsIdentities] [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
    [∀ k, (E k).IsStableUnderBaseChangeAgainst E₁] (h₁₀ : E₁ ≤ E₀)
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), E₀ f →
      ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f) :
    SSet.weakCategoricalEquivalences (cartesianNerveToNerve (CartesianMultigridCat E₀ E L n)
      (components E₀ E L n E₁) (components E₀ E L n E₂)) := by
  rw [SSet.weakCategoricalEquivalences_iff]
  intro Q _
  exact cartesianNerveToNerve_isEquivalence_hoFunctor_subcategory
    (C := MultiIndex L n ⥤ C) (fun F ↦ IsCartesianMultigrid E F) (E₀.equifibered _)
    (E₁.equifibered _) (E₂.equifibered _) (equifibered_mono h₁₀)
    (fun _ _ p hp hY ↦ .of_equifibered p hp hY) (fun _ _ _ q p hp ↦ equifibered_comp_iff h₁ q p hp)
    (fun _ _ _ q p hp ↦ equifibered_comp_iff h₂ q p hp) (fun X Y f _ _ hf ↦ by
      obtain ⟨Z, q, p, hq, hp, h⟩ := hfac _ (hf.2 ⊤)
      obtain ⟨H, β, γ, hβ, hγ, h⟩ := equifibered.exists_factorization isTerminalTop hf.1 q p hq hp h
      exact ⟨H, β, γ, hβ, hγ, h⟩) Q

end CartesianMultigridCat

end TauCeti
