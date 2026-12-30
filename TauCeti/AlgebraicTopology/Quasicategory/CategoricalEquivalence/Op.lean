/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# Opposites of categorical equivalences

The opposites of naturally equivalent functors are naturally equivalent, and the opposite of a
categorical equivalence is a categorical equivalence.

## Main results

* `SSet.EquivalentFunctors.of_homotopy`: a natural transformation whose components are equivalences
  is a natural equivalence.
* `SSet.EquivalentFunctors.op`: naturally equivalent functors have naturally equivalent opposites.
* `SSet.QCat.IsCategoricalEquivalence.op`: the opposite of a categorical equivalence.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

variable {X Y : SSet.{u}} {f g : X ⟶ Y}

/-- A natural transformation whose components are equivalences is a natural equivalence. -/
lemma EquivalentFunctors.of_homotopy [Y.Quasicategory] (H : Homotopy f g)
    (hH : ∀ x, (H.component x).IsEquivalence) : EquivalentFunctors f g := by
  refine iff_exists_edge.2 ⟨(ihomEdgeEquiv _ _).symm H,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_⟩
  simpa only [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] using hH x

/-- Naturally equivalent functors have naturally equivalent opposites. -/
theorem EquivalentFunctors.op [Y.Quasicategory] (h : EquivalentFunctors f g) :
    EquivalentFunctors (opFunctor.map f) (opFunctor.map g) := by
  obtain ⟨H, hH⟩ := h.symm.exists_homotopy
  refine .of_homotopy H.op fun x ↦ ?_
  rw [Homotopy.component_op]
  exact (Edge.isEquivalence_iff_of_edge_eq ((Edge.op_edge _).trans
    (Edge.opEquiv_edge _).symm)).2 ((Edge.isEquivalence_opEquiv_iff _).2 (hH _))

/-- The opposite of a categorical equivalence is a categorical equivalence. -/
theorem QCat.IsCategoricalEquivalence.op {C D : QCat.{u}} {F : C ⟶ D}
    (hF : IsCategoricalEquivalence F) : IsCategoricalEquivalence (opMap F) := by
  obtain ⟨G, h₁, h₂⟩ := hF.exists_equivalentFunctors
  obtain ⟨e₁, he₁⟩ := EquivalentFunctors.iff_exists_edge.1 h₁.symm.op
  obtain ⟨e₂, he₂⟩ := EquivalentFunctors.iff_exists_edge.1 h₂.op
  let G' : D.opposite ⟶ C.opposite := opMap (ObjectProperty.homMk G)
  obtain ⟨η⟩ : Nonempty (𝟙 C.opposite ≅ opMap F ≫ G') := nonempty_iso_of_isEquivalence he₁
  obtain ⟨ε⟩ : Nonempty (G' ≫ opMap F ≅ 𝟙 D.opposite) := nonempty_iso_of_isEquivalence he₂
  exact (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨.mkOfAdjointifyCounit η ε, rfl⟩

end SSet
