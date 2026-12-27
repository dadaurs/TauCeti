/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Moving the vertex of a colimit cocone along an equivalence

In a quasicategory `C`, the vertices of colimit cocones of a diagram form a class closed under
equivalence: a colimit cocone with vertex `y` and an equivalence between `y` and `x` give a colimit
cocone with vertex `x` (`SSet.coslice.IsColimit.exists_π_app_eq`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.9.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet.coslice

open HomotopyCategory

variable {C K : SSet.{u}} [Quasicategory C] {p : K ⟶ C} {c : (coslice p) _⦋0⦌}

/-- A colimit cocone can be moved along an equivalence of its vertex. -/
theorem IsColimit.exists_π_app_eq (hc : IsColimit p c) {x : C _⦋0⦌}
    (i : mk ((π p).app _ c) ≅ mk x) : ∃ c' : (coslice p) _⦋0⦌,
      IsColimit p c' ∧ (π p).app _ c' = x := by
  obtain ⟨e, he⟩ := homMk_surjective i.hom
  obtain ⟨c', rfl, e', he'⟩ := LeftFibration.exists_edge_lift (π p) e
  refine ⟨c', (hc.isColimit_iff_isEquivalence_map_π e').2 ?_, rfl⟩
  rw [Edge.isEquivalence_iff_of_edge_eq (e' := e) (by rw [Edge.map_edge, he']),
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, he]
  infer_instance

end SSet.coslice
