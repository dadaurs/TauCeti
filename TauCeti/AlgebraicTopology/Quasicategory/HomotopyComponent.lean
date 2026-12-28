/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Equivalences of functors and homotopies

An edge of `Fun(K, C)` is a homotopy between two maps `K ⟶ C`. For a quasicategory `C` it is an
equivalence exactly when the components of the homotopy are equivalences.

## Main results

* `SSet.Homotopy.isEquivalence_ihomEdgeEquiv_symm_iff`: equivalences of functors are homotopies
  whose components are equivalences.
* `SSet.Homotopy.exists_of_isEquivalence`: an equivalence of functors gives such a homotopy.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.Homotopy

variable {K C : SSet.{u}} {f g : K ⟶ C}

/-- A homotopy between maps to a quasicategory is an equivalence of functors exactly when its
components are equivalences. -/
theorem isEquivalence_ihomEdgeEquiv_symm_iff [Quasicategory C] (H : Homotopy f g) :
    ((ihomEdgeEquiv _ _).symm H).IsEquivalence ↔ ∀ x, (H.component x).IsEquivalence := by
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  refine forall_congr' fun x ↦ Edge.isEquivalence_iff_of_edge_eq ?_
  rw [ihomEdgeEquiv_symm_map_evalAt_edge, component_edge]

/-- An equivalence of functors gives a homotopy whose components are equivalences. -/
theorem exists_of_isEquivalence (α : Edge ((ihomObj₀Equiv K C).symm f) ((ihomObj₀Equiv K C).symm g))
    (hα : α.IsEquivalence) : ∃ H : Homotopy f g, ∀ x, (H.component x).IsEquivalence := by
  refine ⟨ihomEdgeEquiv _ _ α, fun x ↦ (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (hα.map (evalAt x C))⟩
  rw [component_edge, ← ihomEdgeEquiv_symm_map_evalAt_edge, Equiv.symm_apply_apply]

end SSet.Homotopy
