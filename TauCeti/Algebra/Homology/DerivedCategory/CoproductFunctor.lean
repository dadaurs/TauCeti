/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Coproduct

import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# The derived functor of an exact functor preserves coproducts

Let `F : C₁ ⥤ C₂` be an exact functor between abelian categories with K-injective resolutions that
preserves the coproducts indexed by `J`. A coproduct in the derived category is represented by the
degreewise coproduct of complexes, and the derived functor of `F` is computed by applying `F` in
each degree. Hence the derived functor of `F` preserves the coproducts indexed by `J`.
-/

public section

open CategoryTheory Limits DerivedCategory

variable {C₁ C₂ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
  [TauCeti.HasKInjectiveResolutions C₁] [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
  [TauCeti.HasKInjectiveResolutions C₂]
  {J : Type*} [HasColimitsOfShape (Discrete J) C₁] [HasColimitsOfShape (Discrete J) C₂]

namespace CategoryTheory.Functor

/-- The derived functor of an exact functor preserves the coproducts that the functor preserves. -/
instance preservesColimitsOfShape_mapDerivedCategory (F : C₁ ⥤ C₂) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesColimitsOfShape (Discrete J) F] :
    PreservesColimitsOfShape (Discrete J) F.mapDerivedCategory where
  preservesColimit {G} := by
    -- Represent the diagram by complexes, and compute its coproduct degreewise.
    let K : Discrete J ⥤ CochainComplex C₁ ℤ := Discrete.functor fun j ↦ Q.objPreimage (G.obj ⟨j⟩)
    let e : K ⋙ Q ≅ G := Discrete.natIso fun j ↦ Q.objObjPreimageIso (G.obj j)
    have : PreservesColimitsOfShape (Discrete J) (Q ⋙ F.mapDerivedCategory) :=
      preservesColimitsOfShape_of_natIso F.mapDerivedCategoryFactors.symm
    have : PreservesColimit (K ⋙ Q) F.mapDerivedCategory :=
      TauCeti.preservesColimit_comp_of_preservesColimit Q _
    exact preservesColimit_of_iso_diagram _ e

end CategoryTheory.Functor
