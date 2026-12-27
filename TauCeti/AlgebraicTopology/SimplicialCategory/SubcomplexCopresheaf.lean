/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.CollageSimplex
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Simplicial copresheaves of maps out of a simplicial set

Let `Φ` be a simplicial functor from a simplicial category `C` to simplicial sets, and `A` a
simplicial set. A family of subcomplexes of the simplicial sets `Hom(A, Φ X)` that is stable under
composition with the maps in the image of `Φ` is a simplicial copresheaf on `C`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.ofSubcomplex`: the copresheaf.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory Simplicial SSet

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (Φ : EnrichedFunctor SSet.{v} C SSet.{v}) (A : SSet.{v})
  (U : ∀ X, (A ⟶[SSet] Φ.obj X).Subcomplex)

/-- The simplicial copresheaf given by a family of subcomplexes of the simplicial sets
`Hom(A, Φ X)` that is stable under composition. -/
noncomputable def ofSubcomplex (hU : ∀ X Y, Subcomplex.range
    (((U X).ι ⊗ₘ Φ.map X Y) ≫ eComp SSet A (Φ.obj X) (Φ.obj Y)) ≤ U Y) :
    SimplicialCopresheaf C where
  obj X := U X
  act X Y := Subcomplex.lift _ (hU X Y)
  act_id X := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerLeft_comp_tensorHom_assoc,
      rightUnitor_inv_comp_tensorHom_assoc, Category.id_comp, Φ.map_id, e_comp_id,
      Category.comp_id]
  act_comp X Y Z := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc, Φ.map_comp]
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_inv_naturality_assoc, e_assoc]

/-- The action of a morphism `f` on `ofSubcomplex Φ A U` is composition with its image under `Φ`. -/
lemma toFunctor_ofSubcomplex_map_ι (hU) {X Y : C} (f : X ⟶ Y) (g : Φ.obj X ⟶ Φ.obj Y)
    (h : eHomEquiv SSet f ≫ Φ.map X Y = eHomEquiv SSet g) :
    (ofSubcomplex Φ A U hU).toFunctor.map f ≫ (U Y).ι =
      (U X).ι ≫ eHomWhiskerLeft SSet A g := by
  change ((ρ_ (U X : SSet)).inv ≫ (U X : SSet) ◁ eHomEquiv SSet f ≫ Subcomplex.lift _ (hU X Y)) ≫
    (U Y).ι = _
  rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, whiskerLeft_comp_tensorHom_assoc, h,
    rightUnitor_inv_comp_tensorHom_assoc, eHomWhiskerLeft]

end CategoryTheory.SimplicialCopresheaf
