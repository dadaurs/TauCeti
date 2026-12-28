/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckLocalization
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Descent of admissible diagrams

Inverting the endpoint tests suffices for a map to correspondences to come
from a Cartesian grid up to natural equivalence of the associated diagrams.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)}

lemma inverts_iff {W : Set (X _⦋1⦌)} {f : X ⟶ C} :
    Inverts W f ↔ ∀ w ∈ W, ((Edge.mk' w).map f).IsEquivalence :=
  forall_congr' fun w ↦ forall_congr' fun _ ↦
    Edge.isEquivalence_mk'_edge_iff ((Edge.mk' w).map f)

variable [Quasicategory C]

lemma IsAdmissible.of_isEquivalence (hE : IsGeometricSetup C E)
    {F G : twistedArrow.obj X ⟶ C} {e : Edge ((ihomObj₀Equiv _ _).symm F)
      ((ihomObj₀Equiv _ _).symm G)} (he : e.IsEquivalence) (hg : IsAdmissible E G) :
    IsAdmissible E F := by
  let H := ihomEdgeEquiv F G e
  refine of_isCartesian hE (H.isCartesian_of_isEquivalence fun x ↦ ?_) hg
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt e).1 he x)
  have he' : e = (ihomEdgeEquiv _ _).symm H := ((ihomEdgeEquiv _ _).symm_apply_apply e).symm
  rw [he', ihomEdgeEquiv_symm_map_evalAt_edge, yonedaEquiv_comp, yonedaEquiv_lift_const_id]
  rfl

namespace IsGrid

/-- Recognition up to natural equivalence on twisted arrows. -/
theorem exists_transfer_of_inverts (hE : IsGeometricSetup C E)
    (g : X ⊗ Y.op ⟶ corr C E) (hg : Inverts (marked X Y) (toTwistedArrow g)) :
    ∃ (s : X ⊗ Y ⟶ C) (h : IsGrid E s)
      (e : Edge ((ihomObj₀Equiv _ _).symm (toTwistedArrow h.transfer))
        ((ihomObj₀Equiv _ _).symm (toTwistedArrow g))), e.IsEquivalence := by
  obtain ⟨s, e, he⟩ := (isLocalization_projection X Y).exists_factorization_up_to_equivalence
    (toTwistedArrow g) (inverts_iff.mp hg)
  have h := IsAdmissible.of_isEquivalence hE he (isAdmissible_toTwistedArrow g)
  refine ⟨s, (isAdmissible_projection_iff _).mp h, ?_⟩
  rw [toTwistedArrow_transfer]
  exact ⟨e, he⟩

end IsGrid

end SSet.corr
