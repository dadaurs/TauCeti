/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import Mathlib.CategoryTheory.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Final.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Colimits over essentially small quasicategories

A quasicategory with small colimits has colimits of all diagrams indexed by a locally small
quasicategory whose homotopy category is essentially small
(`SSet.HasColimitsOfSize.exists_isColimit_of_essentiallySmall`): such a quasicategory has a small
model, and categorical equivalences are final.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

/-- A quasicategory with small colimits has colimits indexed by the locally small quasicategories
with an essentially small homotopy category. -/
theorem HasColimitsOfSize.exists_isColimit_of_essentiallySmall {K C : SSet.{max w u}}
    [HasColimitsOfSize.{w, u} C] [Quasicategory C] [Quasicategory K] [IsLocallySmall.{w} K]
    [EssentiallySmall.{w} K.HomotopyCategory] (p : K ⟶ C) : ∃ c, coslice.IsColimit p c := by
  obtain ⟨L, _, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u} K
  have := small_sigma_uliftFunctor.{w, w, u} L
  exact (coslice.exists_isColimit_iff_of_isFinal hf.isFinal (by rw [Category.comp_id]; rfl)).1
    (HasColimitsOfSize.exists_isColimit_of_small.{w, u} (f ≫ p))

end SSet
