/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckRecognition
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramTransport
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.TwistedLocalization
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Product

/-!
# Localization at the two endpoints of a grid

The projection used in Cartesian transfer is a localization. In particular
a necessary condition for a map into correspondences to arise by transfer
is inversion of a specified class of one-dimensional tests on twisted arrows.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The edges contracting intervals at the upper end. -/
def verticalEdges (X : SSet.{u}) : Set ((twistedArrow.obj X) _⦋1⦌) :=
  (twistedArrowOpIso X).inv.app _ ⁻¹' horizontalEdges X.op

private lemma project_op (X : SSet.{u}) :
    upperProjection X.op ≫ (opFunctorCompOpFunctorIso.app X).hom =
      (twistedArrowOpIso X).hom ≫ twistedArrowProjection.app X := by
  have h := (upperProjection_comp (𝟙 X.op)).symm
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

theorem isLocalization_twistedArrowProjection (X : SSet.{u}) :
    IsLocalization (twistedArrowProjection.app X) (verticalEdges X) := by
  refine (isLocalization_upperProjection X.op).of_iso_preimage
    (twistedArrowOpIso X) (opFunctorCompOpFunctorIso.app X) ?_
  rw [project_op, Iso.inv_hom_id_assoc]

namespace IsGrid

/-- Tests for descent in one coordinate at a time. -/
def marked (X Y : SSet.{u}) : Set ((twistedArrow.obj (X ⊗ Y.op)) _⦋1⦌) :=
  verticalEdges X ×ˢ Set.range ((twistedArrow.obj Y.op).σ 0) ∪
    Set.range ((twistedArrow.obj X).σ 0) ×ˢ horizontalEdges Y.op

theorem isLocalization_projection (X Y : SSet.{u}) :
    IsLocalization (projection X Y) (marked X Y) := by
  refine (isLocalization_twistedArrowProjection X).tensorHom ?_
  refine (isLocalization_upperProjection Y.op).of_iso_preimage
    (Iso.refl _) (opFunctorCompOpFunctorIso.app Y) ?_
  rw [project_op, Iso.refl_inv, Category.id_comp]

lemma inverts_transfer [Quasicategory C] {s : X ⊗ Y ⟶ C} (h : IsGrid E s) :
    Inverts (marked X Y) (toTwistedArrow h.transfer) := by
  rw [toTwistedArrow_transfer]
  intro w hw
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (isEquivalence_map_comp _ (isLocalization_projection X Y).isIso_homotopyCategoryHomMk_map
      s w hw)
  rfl

end IsGrid

end SSet.corr
