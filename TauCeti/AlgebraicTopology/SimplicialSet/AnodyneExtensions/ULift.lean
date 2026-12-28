/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import TauCeti.AlgebraicTopology.SimplicialSet.HornULift

/-!
# Universe lifts of inner anodyne extensions

The universe lift of an inner anodyne extension is an inner anodyne extension
(`SSet.innerAnodyneExtensions_uliftFunctor_map`). Inner anodyne extensions are the retracts of
transfinite compositions of pushouts of coproducts of inner horn inclusions, and the universe lift
preserves the colimits which occur here.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe v u

namespace SSet

/-- The universe lift preserves colimits. -/
private lemma preservesColimitsOfShape_uliftFunctor (J : Type*) [Category* J]
    [HasColimitsOfShape J (Type u)] : PreservesColimitsOfShape J uliftFunctor.{v, u} :=
  inferInstanceAs (PreservesColimitsOfShape J
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))

/-- The universe lift of an inner anodyne extension is an inner anodyne extension. -/
theorem innerAnodyneExtensions_uliftFunctor_map {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) : innerAnodyneExtensions (uliftFunctor.{v}.map i) := by
  let T : MorphismProperty SSet.{u} :=
    innerAnodyneExtensions.{max u v}.inverseImage uliftFunctor.{v}
  have := preservesColimitsOfShape_uliftFunctor.{v, u} WalkingSpan
  have hI : innerHornInclusions.{u} ≤ T := by
    rintro _ _ _ ⟨k, h₀, h₁⟩
    exact (innerAnodyneExtensions.arrow_mk_iso_iff (hornιUliftIso _ k)).2
      (innerAnodyneExtensions.horn_ι h₀ h₁)
  have : T.IsStableUnderCobaseChange :=
    .mk' fun _ _ _ f g _ hg ↦ innerAnodyneExtensions.of_isPushout
      ((IsPushout.of_hasPushout f g).map uliftFunctor.{v}).flip hg
  have : IsStableUnderCoproducts.{u} T := by
    have (J : Type u) := preservesColimitsOfShape_uliftFunctor.{v, u} (Discrete J)
    infer_instance
  have : IsStableUnderTransfiniteComposition.{u} T :=
    { isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
        have (K : Type u) [Preorder K] := preservesColimitsOfShape_uliftFunctor.{v, u} K
        have : PreservesWellOrderContinuousOfShape J uliftFunctor.{v, u} := { }
        infer_instance }
  have hle : innerHornInclusions.{u}.rlp.llp ≤ T := by
    rw [llp_rlp_of_hasSmallObjectArgument.{u}, retracts_le_iff, transfiniteCompositions_le_iff,
      pushouts_le_iff, coproducts_le_iff]
    exact hI
  exact hle _ hi

end SSet
