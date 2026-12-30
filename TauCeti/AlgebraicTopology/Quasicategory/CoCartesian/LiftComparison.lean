/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation

/-!
# Comparison of coCartesian lifts

Two coCartesian lifts of the same edge with the same source are equivalent. We give this statement
for maps between the targets which are not assumed to lie in a fibre by definition.

## Main results

* `SSet.Edge.IsCoCartesian.isEquivalence_of_map_compStruct`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.5.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.Edge

variable {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} [CoCartesianFibration p]
  {x y y' : X _⦋0⦌}

/-- A map between two coCartesian lifts of the same edge which lies over an identity is an
equivalence. -/
theorem IsCoCartesian.isEquivalence_of_map_compStruct {f : Edge x y} {f' : Edge x y'}
    (hf : f.IsCoCartesian p) (hf' : f'.IsCoCartesian p) {g : Edge y y'} (c : CompStruct f g f')
    (hc : p.app _ c.simplex = S.σ 1 (p.app _ f.edge)) : g.IsEquivalence := by
  refine (isEquivalence_iff_isCoCartesian_and_isEquivalence_map g p).2
    ⟨hf.right_of_compStruct hf' c, ?_⟩
  refine (isEquivalence_iff_of_edge_eq ?_).1 (isEquivalence_id (p.app _ y))
  rw [map_edge, ← c.d₀, δ_naturality_apply, hc, id_edge]
  exact ((S.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
    (congrArg _ (f.map p).tgt_eq)).symm

end SSet.Edge
