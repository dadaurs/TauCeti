/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coslice
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Pointed objects of a quasicategory

Let `x` be a terminal vertex of a quasicategory `C`. The quasicategory `C_*` of *pointed objects* of
`C` is the coslice `C_{x/}`: an object is an object `y` of `C` with a map `x ⟶ y`. It has a zero
object, the identity of `x`, and it has the small limits that `C` has.

## Main definitions and results

* `SSet.pointedObjects x`: the quasicategory of objects of `C` under the vertex `x`.
* `SSet.pointedObjects.hasZeroVertex`: it has a zero vertex if `x` is terminal and `C` has small
  limits.

## References

* J. Lurie, *Higher Topos Theory*, Definition 7.2.2.1 and Lemma 7.2.2.8.
* J. Lurie, *Higher Algebra*, Notation 1.4.2.5.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- The quasicategory of objects of `C` under a vertex `x`. If `x` is terminal, these are the
*pointed objects* of `C`. -/
noncomputable abbrev pointedObjects {C : SSet.{u}} (x : C _⦋0⦌) : SSet.{u} :=
  coslice (const x : Δ[0] ⟶ C)

namespace pointedObjects

/-- The quasicategory of pointed objects has a zero vertex, the identity of the terminal vertex. -/
theorem hasZeroVertex {C : SSet.{max w u}} [Quasicategory C] [HasLimitsOfSize.{w, u} C]
    {x : C _⦋0⦌} (hx : C.IsTerminalVertex x) : (pointedObjects x).HasZeroVertex := by
  have hi := coslice.isInitialVertex_idVertex x
  obtain ⟨d, hd⟩ := HasLimitsOfSize.exists_isTerminalVertex.{w, u} (C := pointedObjects x)
  obtain ⟨e⟩ := hd.nonempty_edge (coslice.idVertex x)
  -- The projection to `C` reflects equivalences and sends `e` to an edge of terminal vertices.
  have he : e.IsEquivalence := by
    rw [← Edge.isEquivalence_map_iff_of_leftFibration (coslice.π _)]
    refine (IsTerminalVertex.nonempty_invStruct ?_
      (PreservesLimitsOfSize.isTerminalVertex_map.{w, u} (coslice.π _) hd) _).some.isEquivalence
    rwa [coslice.π_app_idVertex]
  exact hasZeroVertex_iff.2 ⟨_, (isZeroVertex_iff _).2
    ⟨hi, (isTerminalVertex_iff_of_isEquivalence e he).2 hd⟩⟩

end pointedObjects

end SSet
