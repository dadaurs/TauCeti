/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Basic

/-!
# Derivability structures given by full subcategories

Let `Φ : LocalizerMorphism W₁ W₂` be a left derivability structure whose functor
`Φ.functor : C₁ ⥤ C₂` is fully faithful. For example, `C₁` is a full subcategory of `C₂` whose
objects have a resolving property, and `W₁` is the class of the morphisms of `C₁` that are in `W₂`.
This file proves that the functor between the localized categories induced by `Φ` is an equivalence.
So the localization of `C₂` is also a localization of `C₁`.

The functor `G` between the localized categories is essentially surjective by the existence of left
resolutions. It is fully faithful because the square of `Φ` is Guitart exact: a morphism
`G.obj Y ⟶ G.obj (L₁.obj X)` corresponds to a morphism from `G.obj Y` to the image of `X` in the
localization of `C₂`. The category of its factorizations `Y ⟶ L₁.obj X₁`,
`Φ.functor.obj X₁ ⟶ Φ.functor.obj X` is connected, and each factorization gives a morphism
`Y ⟶ L₁.obj X`.

## Main results

* `CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_isLeftDerivabilityStructure`: a left
  derivability structure with a fully faithful functor is a localized equivalence.

## References

* B. Kahn and G. Maltsiniotis, *Structures de dérivabilité*, Adv. Math. 218 (2008), 1286–1318.
-/

public section

namespace CategoryTheory.LocalizerMorphism

open TwoSquare

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} (Φ : LocalizerMorphism W₁ W₂)
  [Φ.functor.Full] [Φ.functor.Faithful]

section

variable {D₁ D₂ : Type*} [Category* D₁] [Category* D₂] {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  {G : D₁ ⥤ D₂} (e : Φ.functor ⋙ L₂ ≅ L₁ ⋙ G) [GuitartExact e.inv]

include e

/-- If the square of a fully faithful functor `Φ.functor` is Guitart exact, then the functor `G`
between the localized categories is bijective on morphisms with target `L₁.obj X`. -/
private lemma map_bijective_of_guitartExact (Y : D₁) (X : C₁) :
    Function.Bijective (G.map : (Y ⟶ L₁.obj X) → _) := by
  refine ⟨fun u v h ↦ ?_, fun g ↦ ?_⟩
  · -- `(X, u, 𝟙)` and `(X, v, 𝟙)` are objects of the same connected category, and the morphism
    -- `a ≫ L₁.map b` is constant on its objects `(X₁, a, Φ.functor.map b)`.
    have := (guitartExact_iff_isConnected_rightwards _).1 ‹GuitartExact e.inv›
      (G.map u ≫ e.inv.app X)
    have huv : u ≫ L₁.map (Φ.functor.preimage (𝟙 _)) = v ≫ L₁.map (Φ.functor.preimage (𝟙 _)) :=
      constant_of_preserves_morphisms
        (J := StructuredArrowRightwards e.inv (G.map u ≫ e.inv.app X))
        (fun j ↦ j.hom.left ≫ L₁.map (Φ.functor.preimage j.right.hom)) (fun j₁ j₂ φ ↦ by
          have h : j₁.hom.left ≫ L₁.map φ.right.left = j₂.hom.left :=
            congr_arg CommaMorphism.left (StructuredArrow.w φ)
          rw [← h, Category.assoc, ← L₁.map_comp]
          congr 2
          exact Φ.functor.map_injective (by simp))
        (.mk _ _ X u (𝟙 _) (by simp)) (.mk _ _ X v (𝟙 _) (by simp [h]))
    simpa using huv
  · have := (guitartExact_iff_isConnected_rightwards _).1 ‹GuitartExact e.inv› (g ≫ e.inv.app X)
    obtain ⟨j⟩ : Nonempty (StructuredArrowRightwards e.inv (g ≫ e.inv.app X)) := inferInstance
    obtain ⟨X₁, a, b, h, -⟩ := StructuredArrowRightwards.mk_surjective j
    obtain ⟨b, rfl⟩ := Φ.functor.map_surjective b
    refine ⟨a ≫ L₁.map b, ?_⟩
    have := e.inv.naturality b
    dsimp at this
    rw [← cancel_mono (e.inv.app X), G.map_comp, Category.assoc, this, h]

private lemma isEquivalence_of_guitartExact [L₁.EssSurj] [(Φ.functor ⋙ L₂).EssSurj] :
    G.IsEquivalence where
  full := ⟨fun {Y Z} g ↦ by
    obtain ⟨f, hf⟩ := (map_bijective_of_guitartExact Φ e Y _).2
      (g ≫ G.map (L₁.objObjPreimageIso Z).inv)
    exact ⟨f ≫ (L₁.objObjPreimageIso Z).hom, by simp [G.map_comp, hf]⟩⟩
  faithful := ⟨fun {Y Z u v} huv ↦ by
    rw [← cancel_mono (L₁.objObjPreimageIso Z).inv]
    exact (map_bijective_of_guitartExact Φ e Y _).1 (by simp [huv])⟩
  essSurj := ⟨fun X ↦
    ⟨_, ⟨(e.app _).symm ≪≫ (Φ.functor ⋙ L₂).objObjPreimageIso X⟩⟩⟩

end

/-- A left derivability structure whose functor is fully faithful induces an equivalence of the
localized categories. -/
theorem isLocalizedEquivalence_of_isLeftDerivabilityStructure [Φ.IsLeftDerivabilityStructure] :
    Φ.IsLocalizedEquivalence :=
  have := Localization.essSurj W₁.Q W₁
  have := Φ.essSurj_of_hasLeftResolutions W₂.Q
  ⟨isEquivalence_of_guitartExact Φ (Φ.catCommSq W₁.Q W₂.Q).iso⟩

end CategoryTheory.LocalizerMorphism
