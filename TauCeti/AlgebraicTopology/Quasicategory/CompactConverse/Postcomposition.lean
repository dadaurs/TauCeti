/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.FullInclusion
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism

/-!
# Lifting natural transformations through the inclusion of compact objects

The diagram comparison for full subcategories induces a fully faithful
postcomposition functor on hom-categories in the bicategory of quasicategories.
-/

public section

open CategoryTheory CategoryTheory.Bicategory Simplicial MonoidalClosed

universe u w

namespace SSet.QCat

variable {X Y Z : QCat.{u}} {f g : X ⟶ Y} (k : Y ⟶ Z)

/-- The base morphism of a right whisker is obtained by applying the induced
functor on homotopy categories. -/
lemma whiskerRight_base_eq_map (α : f ⟶ g) :
    (α ▷ k).base = (SSet.mapHomotopyCategory ((ihom X.obj).map k.hom)).map α.base := by
  have : (X ⟶[SSet] Y).Quasicategory := inferInstanceAs ((ihom X.obj).obj Y.obj).Quasicategory
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective α.base
  have h := whiskerRight_base_eq α k e (by
    erw [← he, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl)
  rw [h]
  erw [← he, mapHomotopyCategory_map_homMk, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Full faithfulness on diagrams gives a lift of natural transformations
that is unique as a 2-morphism of quasicategories. -/
noncomputable def fullyFaithfulPostcomposing
    [SSet.IsFullyFaithful ((ihom X.obj).map k.hom)] :
    ((postcomposing X Y Z).obj k).FullyFaithful := by
  let T := SSet.mapHomotopyCategory ((ihom X.obj).map k.hom)
  refine ⟨fun {f g} α ↦ CatEnrichedOrdinary.Hom.mk (T.preimage α.base), ?_, ?_⟩
  · intro f g α
    apply CatEnrichedOrdinary.Hom.ext
    exact (whiskerRight_base_eq_map k _).trans
      (T.map_preimage (X := CatEnrichedOrdinary.homEquiv f)
        (Y := CatEnrichedOrdinary.homEquiv g) α.base)
  · intro f g α
    apply CatEnrichedOrdinary.Hom.ext
    exact (congrArg (fun x ↦ T.preimage x) (whiskerRight_base_eq_map k α)).trans
      (T.preimage_map α.base)

/-- Postcomposition with the inclusion of κ-compact objects is fully faithful. -/
noncomputable def fullyFaithfulPostcomposingCompactPartι (X Y : QCat.{u}) (κ : Cardinal.{w}) :
    ((postcomposing X (compactPart Y κ) Y).obj (compactPartι Y κ)).FullyFaithful := by
  have : SSet.IsFullyFaithful ((ihom X.obj).map (Y.obj.compactObjects κ).ι) := by
    rw [compactObjects_eq]
    infer_instance
  exact @fullyFaithfulPostcomposing X _ _ (compactPartι Y κ) this

end SSet.QCat
