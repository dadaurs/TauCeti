/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Collapsing an iterated cone

The map `SSet.join.coneCollapse K : (K ⋆ Δ[0]) ⋆ Δ[0] ⟶ K ⋆ Δ[0]` identifies the two cone points.
It is a retraction of both inclusions of `K ⋆ Δ[0]`, the one of the cone and the one given by `K`
and the outer cone point. Composing with it turns a cocone under a diagram on `K` into a cocone
under the cocone itself, with the same cone point.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.8.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet.join

/-- The map `(K ⋆ Δ[0]) ⋆ Δ[0] ⟶ K ⋆ Δ[0]` that identifies the two cone points. -/
noncomputable def coneCollapse (K : SSet.{u}) : join (join K Δ[0]) Δ[0] ⟶ join K Δ[0] :=
  (associator _ _ _).hom ≫ map (𝟙 _) (stdSimplex.isTerminalObj₀.from _)

variable (K : SSet.{u})

@[reassoc (attr := simp)]
lemma inl_coneCollapse : inl (join K Δ[0]) Δ[0] ≫ coneCollapse K = 𝟙 _ := by
  rw [coneCollapse, inl_associator_hom_assoc, ← map_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (inl _ _ ≫ _) (𝟙 _), map_id]

@[reassoc (attr := simp)]
lemma inr_coneCollapse : inr (join K Δ[0]) Δ[0] ≫ coneCollapse K = inr K Δ[0] := by
  rw [coneCollapse, inr_associator_hom_assoc, inr_map,
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (inr _ _ ≫ _) (𝟙 _), Category.id_comp]

@[reassoc (attr := simp)]
lemma map_inl_id_coneCollapse : map (inl K Δ[0]) (𝟙 Δ[0]) ≫ coneCollapse K = 𝟙 _ := by
  rw [coneCollapse, map_inl_id_associator_hom_assoc, ← map_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (inr _ _ ≫ _) (𝟙 _), map_id]

@[reassoc (attr := simp)]
lemma map_inr_id_coneCollapse : map (inr K Δ[0]) (𝟙 Δ[0]) ≫ coneCollapse K =
    stdSimplex.isTerminalObj₀.from _ ≫ inr K Δ[0] := by
  rw [coneCollapse, ← inr_associator_inv_assoc, Iso.inv_hom_id_assoc, inr_map]

end SSet.join
