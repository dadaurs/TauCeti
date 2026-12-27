/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Gluing
public import TauCeti.CategoryTheory.MorphismProperty.WideSubcategoryPullback
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategoryPullback

/-!
# Gluing along the cartesian nerve in subcategories

The gluing theorem for the diagonal cartesian nerve asks that every morphism of the category
factor. We apply it to the category whose objects are the objects of `C` with a property `P` and
whose morphisms lie in a class `W` of morphisms of `C`. It then suffices to factor the morphisms
of `W`, and all other conditions can be checked in `C`.

## Main declarations

* `TauCeti.cartesianNerveToNerve_isEquivalence_hoFunctor_subcategory`: gluing for the category of
  the objects satisfying `P` and the morphisms in `W`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorem 0.1.
-/

public section

open CategoryTheory SSet

universe u v

namespace TauCeti

variable {C : Type u} [Category.{v} C]

/-- **Gluing along the cartesian nerve in a subcategory.** Let `W` be a class of morphisms of `C`
which is stable under composition and satisfies the usual cancellation property, and let `P` be a
property of objects which is inherited along the morphisms of `E₁`. If `E₁` and `E₂` are contained
in `W` and every morphism of `W` between objects satisfying `P` factors as a morphism of `E₂`
followed by one of `E₁`, then restriction to the diagonal cartesian nerve is an equivalence on
homotopy categories of diagrams for the category of these objects and morphisms. -/
theorem cartesianNerveToNerve_isEquivalence_hoFunctor_subcategory (P : ObjectProperty C)
    (W E₁ E₂ : MorphismProperty C) [W.IsMultiplicative] [W.HasOfPostcompProperty W]
    [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.HasPullbacks] [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChangeAgainst E₁]
    [(E₁ ⊓ E₂).IsStableUnderBaseChange] (hW₁ : E₁ ≤ W)
    (hP : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), E₁ p → P Y → P X)
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P X → P Y → W f →
      ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)
    (Q : SSet.{max u v}) [Q.Quasicategory] :
    (SSet.hoFunctor.map ((MonoidalClosed.pre (cartesianNerveToNerve
      (WideSubcategory (W.inverseImage P.ι))
      ((E₁.inverseImage P.ι).inverseImage (wideSubcategoryInclusion _))
      ((E₂.inverseImage P.ι).inverseImage (wideSubcategoryInclusion _)))).app
        Q)).toFunctor.IsEquivalence := by
  let V := W.inverseImage P.ι
  have hV : E₁.inverseImage P.ι ≤ V := fun _ _ f hf ↦ hW₁ _ hf
  have : V.HasOfPostcompProperty V := ⟨fun f g hg h ↦ W.of_postcomp f.hom g.hom hg h⟩
  have : (E₁.inverseImage P.ι).HasPullbacks := ObjectProperty.hasPullbacks_inverseImage hP
  have : (E₁.inverseImage P.ι).IsStableUnderBaseChange :=
    ObjectProperty.isStableUnderBaseChange_inverseImage hP E₁ le_rfl
  have : (E₂.inverseImage P.ι).IsStableUnderBaseChangeAgainst (E₁.inverseImage P.ι) :=
    ObjectProperty.isStableUnderBaseChangeAgainst_inverseImage hP E₂
  have : ((E₁ ⊓ E₂).inverseImage P.ι).IsStableUnderBaseChange :=
    ObjectProperty.isStableUnderBaseChange_inverseImage hP (E₁ ⊓ E₂) inf_le_left
  have := WideSubcategory.hasPullbacks_inverseImage hV
  have := WideSubcategory.isStableUnderBaseChange_inverseImage hV (E₁.inverseImage P.ι) le_rfl
  have := WideSubcategory.isStableUnderBaseChangeAgainst_inverseImage hV (E₂.inverseImage P.ι)
  have : (((E₁.inverseImage P.ι).inverseImage (wideSubcategoryInclusion V)) ⊓
      ((E₂.inverseImage P.ι).inverseImage (wideSubcategoryInclusion V))).IsStableUnderBaseChange :=
    WideSubcategory.isStableUnderBaseChange_inverseImage hV ((E₁ ⊓ E₂).inverseImage P.ι)
      fun _ _ _ h ↦ h.1
  refine cartesianNerveToNerve_isEquivalence_hoFunctor (WideSubcategory V)
    ((E₁.inverseImage P.ι).inverseImage (wideSubcategoryInclusion V))
    ((E₂.inverseImage P.ι).inverseImage (wideSubcategoryInclusion V))
    (fun _ _ _ _ _ hp ↦ h₁ _ _ hp) (fun _ _ _ _ _ hp ↦ h₂ _ _ hp) (fun X Y f ↦ ?_) Q
  obtain ⟨Z, q, p, hq, hp, h⟩ := hfac f.hom.hom X.obj.property Y.obj.property f.property
  have hqW : W q := W.of_postcomp q p (hW₁ _ hp) (h ▸ f.property)
  exact ⟨⟨⟨Z, hP p hp Y.obj.property⟩⟩, ⟨ObjectProperty.homMk q, hqW⟩,
    ⟨ObjectProperty.homMk p, hW₁ _ hp⟩, hq, hp,
    WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ h)⟩

end TauCeti
