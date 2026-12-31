/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.HomotopyCategoryCriterion

/-!
# Equivalent maps out of a nerve define isomorphic functors to the homotopy category

## Main results

* `SSet.nerveHoFunctor_comp`: compatibility with composition.
* `SSet.EquivalentFunctors.nonempty_iso_nerveHoFunctor`: equivalent maps define isomorphic functors.
-/

public section

open CategoryTheory Simplicial

universe v u

namespace SSet

/-- The functor to the homotopy category of a composite. -/
lemma nerveHoFunctor_comp {C : Type u} [Category.{v} C] {D E : SSet.{max u v}} (Φ : nerve C ⟶ D)
    (k : D ⟶ E) : nerveHoFunctor (Φ ≫ k) = nerveHoFunctor Φ ⋙ mapHomotopyCategory k := (rfl)

/-- Equivalent maps out of a nerve define isomorphic functors to the homotopy category. -/
lemma EquivalentFunctors.nonempty_iso_nerveHoFunctor {C : Type u} [SmallCategory C] {D : SSet.{u}}
    [Quasicategory D] {Φ Φ' : nerve C ⟶ D} (h : EquivalentFunctors Φ Φ') :
    Nonempty (nerveHoFunctor Φ ≅ nerveHoFunctor Φ') := by
  obtain ⟨i⟩ := h.nonempty_iso_mapHomotopyCategory (X := ⟨nerve C, inferInstance⟩)
    (Y := ⟨D, inferInstance⟩) (f := ObjectProperty.homMk Φ) (g := ObjectProperty.homMk Φ')
  exact ⟨Functor.isoWhiskerLeft (nerveHoFunctor (𝟙 (nerve C))) i⟩

end SSet

end
