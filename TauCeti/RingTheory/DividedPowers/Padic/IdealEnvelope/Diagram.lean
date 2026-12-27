/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Relative

/-!
# Diagrams of completed divided power envelopes

A compatible family of ideals on a diagram of commutative algebras gives
a diagram of completed PD envelopes. Naturality and uniqueness are checked
on the original algebras. This applies in particular to a Čech diagram
with the relations of a presentation in every degree.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

universe u v

variable {A : Type u} [CommRing A] {C : Type*} [Category* C]
  {X Y Z : C ⥤ CommAlgCat.{v} A}

/-- A family of ideals preserved by all arrows. -/
structure Relations (X : C ⥤ CommAlgCat.{v} A) where
  /-- The ideal at each object. -/
  ideal (i : C) : Ideal (X.obj i)
  /-- Each arrow carries the source relations into the target relations. -/
  stable {i j : C} (f : i ⟶ j) : (ideal i).map (X.map f).hom.toRingHom ≤ ideal j

variable (p : ℕ) [Fact p.Prime] [∀ i, Algebra ℤ_[p] (X.obj i)]
  [∀ i, Algebra ℤ_[p] (Y.obj i)] [∀ i, Algebra ℤ_[p] (Z.obj i)]
  (I : Relations X) (J : Relations Y) (K : Relations Z)

/-- The completed PD envelopes with transition maps induced by the diagram. -/
@[expose, simps] def diagram : C ⥤ CommAlgCat.{v} A where
  obj i := relative p (I.ideal i)
  map f := relativeMap p (X.map f) (I.stable f)
  map_id i := by
    apply relative_hom_ext
    rw [relativeUnit_map, X.map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply relative_hom_ext
    rw [relativeUnit_map, relativeUnit_map_assoc, relativeUnit_map, X.map_comp, Category.assoc]

/-- Natural unit of the completed envelope diagram. -/
@[expose, simps] def diagramUnit : X ⟶ diagram p I where
  app i := relativeUnit p (I.ideal i)
  naturality _ _ f := (relativeUnit_map p (X.map f) (I.stable f)).symm

/-- Transformations between completed envelope diagrams are determined on
the original algebras. -/
theorem diagram_hom_ext {f g : diagram p I ⟶ diagram p J}
    (h : diagramUnit p I ≫ f = diagramUnit p I ≫ g) : f = g := by
  ext1
  funext i
  exact relative_hom_ext p (I.ideal i) (J.ideal i) (congrArg (fun a ↦ a.app i) h)

variable (a : X ⟶ Y) (ha : ∀ i, (I.ideal i).map (a.app i).hom.toRingHom ≤ J.ideal i)

/-- The map of completed PD diagrams induced by a transformation of pairs. -/
@[expose, simps] def diagramMap : diagram p I ⟶ diagram p J where
  app i := relativeMap p (a.app i) (ha i)
  naturality i j f := by
    apply relative_hom_ext p (I.ideal i) (J.ideal j)
    change relativeUnit p (I.ideal i) ≫ relativeMap p (X.map f) (I.stable f) ≫ _ =
      relativeUnit p (I.ideal i) ≫ _ ≫ relativeMap p (Y.map f) (J.stable f)
    rw [relativeUnit_map_assoc, relativeUnit_map_assoc, relativeUnit_map, relativeUnit_map,
      ← Category.assoc, ← Category.assoc, a.naturality]

@[reassoc] theorem diagramUnit_map :
    diagramUnit p I ≫ diagramMap p I J a ha = a ≫ diagramUnit p J := by
  ext1
  funext i
  exact relativeUnit_map p (a.app i) (ha i)

@[simp] theorem diagramMap_id
    (hi : ∀ i, (I.ideal i).map ((𝟙 X : X ⟶ X).app i).hom.toRingHom ≤ I.ideal i) :
    diagramMap p I I (𝟙 X) hi = 𝟙 _ := by
  apply diagram_hom_ext
  rw [diagramUnit_map, Category.id_comp, Category.comp_id]

theorem diagramMap_comp (b : Y ⟶ Z) (hb : ∀ i, (J.ideal i).map (b.app i).hom.toRingHom ≤ K.ideal i)
    (hc : ∀ i, (I.ideal i).map ((a ≫ b).app i).hom.toRingHom ≤ K.ideal i) :
    diagramMap p I K (a ≫ b) hc = diagramMap p I J a ha ≫ diagramMap p J K b hb := by
  apply diagram_hom_ext
  rw [diagramUnit_map, diagramUnit_map_assoc, diagramUnit_map, Category.assoc]

end TauCeti.periodPDEnvelopeOfIdeal.Completion
