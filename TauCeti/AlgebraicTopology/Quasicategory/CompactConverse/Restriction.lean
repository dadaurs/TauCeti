/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.StrictTriangles
public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.Postcomposition

/-!
# Restricting adjunctions of quasicategories to the compact parts

When both functors preserve κ-compact objects, the unit and counit restrict
along the fully faithful compact inclusions. Faithfulness reflects the two
triangle identities. This yields an adjunction in the bicategory of
quasicategories, including when the compact parts are only essentially small.
-/

public section

open CategoryTheory CategoryTheory.Bicategory SSet SSet.QCat Simplicial

universe u w

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : F ⊣ G)
    {κ : Cardinal.{w}} (hF : PreservesCompactObjects F κ) (hG : PreservesCompactObjects G κ)

-- Use a lift for which the square with the two inclusions commutes definitionally.
private noncomputable def rmap (F : C ⟶ D) (hF : PreservesCompactObjects F κ) :
    compactPart C κ ⟶ compactPart D κ :=
  ObjectProperty.homMk (Subcomplex.lift ((compactPartι C κ).hom ≫ F.hom) (by
    rw [compactObjects_eq]
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 ?_
    exact fun x ↦ (preservesCompactObjects_iff F κ).1 hF x.val
      ((mem_compactObjects_obj_zero_iff _).1 x.property)))

private lemma rmap_eq : rmap F hF = compactPartMap F hF := by
  apply compactPart_hom_ext
  rw [compactPartMap_ι]
  rfl

private noncomputable def runit : 𝟙 (compactPart C κ) ⟶ rmap F hF ≫ rmap G hG :=
  (fullyFaithfulPostcomposingCompactPartι (compactPart C κ) C κ).preimage
    (compactPartι C κ ◁ adj.unit)

private noncomputable def rcounit : rmap G hG ≫ rmap F hF ⟶ 𝟙 (compactPart D κ) :=
  (fullyFaithfulPostcomposingCompactPartι (compactPart D κ) D κ).preimage
    (compactPartι D κ ◁ adj.counit)

private lemma runit_ι :
    runit adj hF hG ▷ compactPartι C κ = compactPartι C κ ◁ adj.unit :=
  (fullyFaithfulPostcomposingCompactPartι (compactPart C κ) C κ).map_preimage
    (X := 𝟙 (compactPart C κ)) (Y := rmap F hF ≫ rmap G hG) (compactPartι C κ ◁ adj.unit)

private lemma rcounit_ι :
    rcounit adj hF hG ▷ compactPartι D κ = compactPartι D κ ◁ adj.counit :=
  (fullyFaithfulPostcomposingCompactPartι (compactPart D κ) D κ).map_preimage
    (X := rmap G hG ≫ rmap F hF) (Y := 𝟙 (compactPart D κ)) (compactPartι D κ ◁ adj.counit)

-- Compare the two factors of each zigzag after postcomposition with the inclusion.
private lemma rleft₁ :
    runit adj hF hG ▷ rmap F hF ▷ compactPartι D κ = compactPartι C κ ◁ adj.unit ▷ F :=
  (whiskerRight_comp' _ (rmap F hF) (compactPartι D κ)).symm.trans
    ((whiskerRight_comp' _ (compactPartι C κ) F).trans
      ((congrArg (· ▷ F) (runit_ι adj hF hG)).trans (whisker_assoc' _ _ _)))

private lemma rleft₂ :
    (rmap F hF ◁ rcounit adj hF hG) ▷ compactPartι D κ = compactPartι C κ ◁ F ◁ adj.counit :=
  (whisker_assoc' _ _ _).trans ((congrArg (rmap F hF ◁ ·) (rcounit_ι adj hF hG)).trans
    ((comp_whiskerLeft' _ _ _).symm.trans (comp_whiskerLeft' (compactPartι C κ) F _)))

private lemma rright₁ :
    (rmap G hG ◁ runit adj hF hG) ▷ compactPartι C κ = compactPartι D κ ◁ G ◁ adj.unit :=
  (whisker_assoc' _ _ _).trans ((congrArg (rmap G hG ◁ ·) (runit_ι adj hF hG)).trans
    ((comp_whiskerLeft' _ _ _).symm.trans (comp_whiskerLeft' (compactPartι D κ) G _)))

private lemma rright₂ :
    rcounit adj hF hG ▷ rmap G hG ▷ compactPartι C κ = compactPartι D κ ◁ adj.counit ▷ G :=
  (whiskerRight_comp' _ (rmap G hG) (compactPartι C κ)).symm.trans
    ((whiskerRight_comp' _ (compactPartι D κ) G).trans
      ((congrArg (· ▷ G) (rcounit_ι adj hF hG)).trans (whisker_assoc' _ _ _)))

private lemma rleft :
    runit adj hF hG ▷ rmap F hF ≫ rmap F hF ◁ rcounit adj hF hG = 𝟙 (rmap F hF) := by
  apply (fullyFaithfulPostcomposingCompactPartι (compactPart C κ) D κ).map_injective
  exact (comp_whiskerRight _ _ (compactPartι D κ)).trans
    ((congrArg₂ (· ≫ ·) (rleft₁ adj hF hG) (rleft₂ adj hF hG)).trans
      ((whiskerLeft_comp _ _ _).symm.trans
        ((congrArg (compactPartι C κ ◁ ·) (QCat.left_triangle adj)).trans
          ((whiskerLeft_id _ _).trans (id_whiskerRight _ _).symm))))

private lemma rright :
    rmap G hG ◁ runit adj hF hG ≫ rcounit adj hF hG ▷ rmap G hG = 𝟙 (rmap G hG) := by
  apply (fullyFaithfulPostcomposingCompactPartι (compactPart D κ) C κ).map_injective
  exact (comp_whiskerRight _ _ (compactPartι C κ)).trans
    ((congrArg₂ (· ≫ ·) (rright₁ adj hF hG) (rright₂ adj hF hG)).trans
      ((whiskerLeft_comp _ _ _).symm.trans
        ((congrArg (compactPartι D κ ◁ ·) (QCat.right_triangle adj)).trans
          ((whiskerLeft_id _ _).trans (id_whiskerRight _ _).symm))))

/-- An adjunction preserving κ-compact objects on both sides restricts to
an adjunction between the quasicategories of κ-compact objects. -/
noncomputable def compactPartAdjunction : compactPartMap F hF ⊣ compactPartMap G hG := by
  rw [← rmap_eq hF, ← rmap_eq hG]
  exact mkAdjunction (runit adj hF hG) (rcounit adj hF hG)
    (rleft adj hF hG) (rright adj hF hG)

end CategoryTheory.Bicategory.Adjunction
