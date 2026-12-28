/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.WeakCategoricalEquivalence
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Weak categorical equivalences and sequential colimits

If all maps in a sequence `A₀ ⟶ A₁ ⟶ ⋯` of simplicial sets are monomorphisms and weak categorical
equivalences, then the map from `A₀` to the colimit is a weak categorical equivalence.

## Main declarations

* `SSet.weakCategoricalEquivalences.ι_app_zero`: the map to a sequential colimit.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

universe u

namespace SSet.weakCategoricalEquivalences

/-- The map from the first term of a sequence of monic weak categorical equivalences to the colimit
is a weak categorical equivalence. -/
theorem ι_app_zero {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    [∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))]
    (h : ∀ n : ℕ, weakCategoricalEquivalences (F.map (homOfLE n.le_succ))) :
    weakCategoricalEquivalences (c.ι.app 0) := by
  refine of_hasLiftingProperty_pre fun j _ Q _ ↦ ?_
  exact HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot hc
    (fun n _ ↦ (h n).hasLiftingProperty_pre j Q)

end SSet.weakCategoricalEquivalences
