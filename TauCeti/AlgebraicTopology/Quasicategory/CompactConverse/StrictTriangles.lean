/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict

/-!
# Strict formulas for adjunctions of quasicategories

The unitors and associators of the bicategory of quasicategories are
identities. We express the triangle identities in this form and provide
a constructor taking the simplified identities as its input.
-/

public section

open CategoryTheory CategoryTheory.Bicategory

universe u
namespace SSet.QCat
variable {A B C D : QCat.{u}}

lemma whisker_assoc' (f : A ⟶ B) {g g' : B ⟶ C} (η : g ⟶ g') (h : C ⟶ D) :
    (f ◁ η) ▷ h = f ◁ η ▷ h := by
  erw [whisker_assoc, associator_hom_eq_id, associator_inv_eq_id,
    Category.id_comp, Category.comp_id]

lemma comp_whiskerLeft' (f : A ⟶ B) (g : B ⟶ C) {h h' : C ⟶ D} (η : h ⟶ h') :
    (f ≫ g) ◁ η = f ◁ g ◁ η := by
  erw [comp_whiskerLeft, associator_hom_eq_id, associator_inv_eq_id,
    Category.id_comp, Category.comp_id]

lemma whiskerRight_comp' {f f' : A ⟶ B} (η : f ⟶ f') (g : B ⟶ C) (h : C ⟶ D) :
    η ▷ (g ≫ h) = η ▷ g ▷ h := by
  erw [whiskerRight_comp_symm, associator_hom_eq_id, associator_inv_eq_id,
    Category.id_comp, Category.comp_id]

variable {F : C ⟶ D} {G : D ⟶ C}

lemma leftZigzag_eq' (η : 𝟙 C ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 D) :
    leftZigzag η ε = η ▷ F ≫ F ◁ ε := by
  erw [leftZigzag_eq, associator_hom_eq_id, Category.id_comp (F ◁ ε)]

lemma rightZigzag_eq' (η : 𝟙 C ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 D) :
    rightZigzag η ε = G ◁ η ≫ ε ▷ G := by
  erw [rightZigzag_eq, associator_inv_eq_id, Category.id_comp (ε ▷ G)]

lemma left_triangle (adj : F ⊣ G) : adj.unit ▷ F ≫ F ◁ adj.counit = 𝟙 F := by
  exact (leftZigzag_eq' adj.unit adj.counit).symm.trans adj.leftZigzag_eq_eqToHom

lemma right_triangle (adj : F ⊣ G) : G ◁ adj.unit ≫ adj.counit ▷ G = 𝟙 G := by
  exact (rightZigzag_eq' adj.unit adj.counit).symm.trans adj.rightZigzag_eq_eqToHom

/-- Construct an adjunction of quasicategories using the strict triangle identities. -/
def mkAdjunction (η : 𝟙 C ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 D)
    (hl : η ▷ F ≫ F ◁ ε = 𝟙 F) (hr : G ◁ η ≫ ε ▷ G = 𝟙 G) : F ⊣ G where
  unit := η
  counit := ε
  left_triangle := by
    erw [leftZigzag_eq', hl, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, eqToHom_trans]
    rfl
  right_triangle := by
    erw [rightZigzag_eq', hr, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, eqToHom_trans]
    rfl

variable (η : 𝟙 C ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 D)
    (hl : η ▷ F ≫ F ◁ ε = 𝟙 F) (hr : G ◁ η ≫ ε ▷ G = 𝟙 G)

@[simp]
lemma mkAdjunction_unit : (mkAdjunction η ε hl hr).unit = η := (rfl)

@[simp]
lemma mkAdjunction_counit : (mkAdjunction η ε hl hr).counit = ε := (rfl)

end SSet.QCat
