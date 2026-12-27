/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivabilityStructure

import TauCeti.CategoryTheory.Generator.Cover
import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# K-flat resolutions from a flat separator

Let `C` be a monoidal abelian category with exact filtered colimits, in which tensoring preserves
colimits, and suppose that `C` has a flat separator `G`. Every object `X` is functorially a quotient
of the flat object `∐_{G ⟶ X} G`, so K-flat complexes form a left derivability structure for
quasi-isomorphisms of unbounded complexes
(`CochainComplex.KFlat.isLeftDerivabilityStructure_localizerMorphism_of_isSeparator`). This is the
input for the derived tensor product `TauCeti.derivedTensor C`.
-/

public section

universe w

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace CochainComplex.KFlat

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HasTensor K L]

/-- **K-flat resolutions from a flat separator.** If a monoidal abelian category with exact filtered
colimits, in which tensoring preserves colimits, has a flat separator, then the inclusion of K-flat
cochain complexes into all cochain complexes is a left derivability structure with respect to
quasi-isomorphisms. -/
theorem isLeftDerivabilityStructure_localizerMorphism_of_isSeparator [LocallySmall.{w} C]
    [HasColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
    [∀ X : C, PreservesColimitsOfSize.{w, w} (tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    {G : C} (hG : IsSeparator G) [PreservesFiniteLimits (tensorLeft G)] :
    (localizerMorphism C).IsLeftDerivabilityStructure := by
  have (X : C) : Epi ((separatorCoverπ.{w} G).app X) := hG.epi_separatorCoverπ_app X
  have := Abelian.hasFiniteBiproducts (C := C)
  have : AB4OfSize.{w} C := AB4.of_AB5 C
  have (X : C) : PreservesFiniteLimits (tensorLeft ((separatorCover.{w} G).obj X)) :=
    (colimit.isColimit _).preservesFiniteLimits_tensorLeft fun _ ↦ ‹_›
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  have : AB5OfSize.{0, 0} C := AB5OfSize_shrink.{0, 0, w, w} C
  have (X : C) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  exact isLeftDerivabilityStructure_localizerMorphism _ (separatorCoverπ.{w} G)

end CochainComplex.KFlat
