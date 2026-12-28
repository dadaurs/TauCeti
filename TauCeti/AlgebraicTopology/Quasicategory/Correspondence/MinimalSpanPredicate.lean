/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramVertices

/-!
# Additional conditions on the vertices of a diagram anima

Requiring a second objectwise property of diagrams is the same as taking
a full simplicial subset of their anima. The isomorphism preserves the
universal family exactly.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet

variable {X : SSet.{u}}

/-- Successive full subcategories amount to the conjunction of the predicates. -/
noncomputable def fullEnhancedSubcategory.andIso (P Q : X _⦋0⦌ → Prop) :
    (X.fullEnhancedSubcategory (fun x ↦ Q x ∧ P x) : SSet) ≅
      ((X.fullEnhancedSubcategory P : SSet).fullEnhancedSubcategory
        (fun x ↦ Q x.val) : SSet) where
  hom :=
    { app := fun _ ↦ ↾fun x ↦ by
        have h := (mem_fullEnhancedSubcategory_obj_iff _ _).1 x.property
        exact ⟨⟨x.val, (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ (h v).2⟩,
          (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ (h v).1⟩
      naturality := by intros; rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ by
        have h := (mem_fullEnhancedSubcategory_obj_iff _ _).1 x.property
        have h' := (mem_fullEnhancedSubcategory_obj_iff _ _).1 x.val.property
        exact ⟨x.val.val, (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ⟨h v, h' v⟩⟩
      naturality := by intros; rfl }
  hom_inv_id := by rfl
  inv_hom_id := by rfl

namespace diagramAnima

variable {A C K : SSet.{u}} (i : A ⟶ X) (a : A ⟶ C) (P Q : (X ⟶ C) → Prop)

/-- The full subcomplex selected by a second condition on diagrams. -/
noncomputable abbrev satisfying :=
  (diagramAnima i a P).fullEnhancedSubcategory (fun x ↦ Q (obj₀Equiv i a P x).val)

/-- Diagrams satisfying two conditions identify with the full subcomplex
on the diagrams satisfying the additional condition. -/
noncomputable def andIso :
    diagramAnima i a (fun g ↦ Q g ∧ P g) ≅ (satisfying i a P Q : SSet) :=
  fullEnhancedSubcategory.andIso (X := (restrictionFiber i a : SSet))
    (fun x ↦ P (ihomObj₀Equiv X C x.val.val)) (fun x ↦ Q (ihomObj₀Equiv X C x.val.val))

lemma homEquiv_andIso [Quasicategory C] (f : K ⟶ diagramAnima i a (fun g ↦ Q g ∧ P g)) :
    (homEquiv i a P (f ≫ (andIso i a P Q).hom ≫ (satisfying i a P Q).ι)).val =
      (homEquiv _ _ _ f).val := by
  rw [homEquiv_apply, homEquiv_apply]
  rfl

end diagramAnima

end SSet
