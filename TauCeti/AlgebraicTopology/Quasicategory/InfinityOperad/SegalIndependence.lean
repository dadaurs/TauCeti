/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.CoCartesianFibration
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.TransportComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# The Segal condition does not depend on the lifts of the inert projections

Let `q : O ⟶ N(Fin_*)` be an inner fibration, `y` an object of `O` over `⟨n⟩` and `p` a coCartesian
fibration over `O`. Any two families of coCartesian lifts of the inert projections at `y` differ by
equivalences between their colors. Hence `p` satisfies the Segal condition along one family if and
only if it does so along the other one.

## Main statements

* `SSet.InertProjectionLifts.isSegalAlong`: independence of the Segal condition from the lifts.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.1.10 and Proposition 2.1.2.12.
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace SSet.InertProjectionLifts

variable {X O : SSet.{u}} {q : O ⟶ nerve FinPointed.{u}} [InnerFibration q] {n : FinPointed.{u}}
  {y : O _⦋0⦌}

omit [InnerFibration q] in
/-- Two families of coCartesian lifts of the inert projections differ by equivalences. -/
theorem exists_isEquivalence (L L' : InertProjectionLifts q n y) (i : Fin n.len) :
    ∃ g : O.Edge (L.color i) (L'.color i), g.IsEquivalence ∧
      Nonempty (Edge.CompStruct (L.edge i) g (L'.edge i)) := by
  have hm {t : (nerve FinPointed.{u}) _⦋0⦌} {z : O _⦋0⦌} (hz : q.app _ z = t) :
      z ∈ (fiber q t).obj _ := by
    simp [mem_fiber_iff, hz, SimplexCategory.const_eq_id]
  obtain ⟨g, hg, c, -⟩ := Edge.IsCoCartesian.exists_isEquivalence
    (y := ⟨L.color i, hm (L.app_color i)⟩) (y' := ⟨L'.color i, hm (L'.app_color i)⟩)
    (L.isCoCartesian i) (L'.isCoCartesian i) ((L'.map_edge i).trans (L.map_edge i).symm)
  exact ⟨g.map (fiber q _).ι, hg.map _, ⟨c⟩⟩

/-- **The Segal condition along one family of coCartesian lifts of the inert projections implies the
Segal condition along any other one.** -/
theorem isSegalAlong (L L' : InertProjectionLifts q n y) {p : X ⟶ O} [CoCartesianFibration p]
    (h : IsSegalAlong p L.edge) : IsSegalAlong p L'.edge := by
  have := quasicategory_of_innerFibration q
  choose g hg c using exists_isEquivalence L L'
  let T i := (CoCartesianFibration.exists_transport p (L.edge i)).some
  let G i := (CoCartesianFibration.exists_transport p (g i)).some
  let T' i := (CoCartesianFibration.exists_transport p (L'.edge i)).some
  refine (isSegalAlong_iff_isCategoricalEquivalence_piFunctor T').2 ?_
  have hT := h.isCategoricalEquivalence_piFunctor T
  have hG := QCat.IsCategoricalEquivalence.piMap fun i ↦
    (G i).isCategoricalEquivalence_functor (hg i)
  obtain ⟨α, hα⟩ : ∃ α : Edge ((ihomObj₀Equiv _ _).symm
      (CoCartesianTransport.piFunctor T ≫ Limits.Pi.map fun i ↦ (G i).functor))
      ((ihomObj₀Equiv _ _).symm (CoCartesianTransport.piFunctor T')), α.IsEquivalence := by
    apply exists_isEquivalence_of_forall_comp_π (X := fun i ↦ (fiber p (L'.color i) : SSet))
    intro i
    rw [Category.assoc, Pi.map_π, CoCartesianTransport.piFunctor_π_assoc,
      CoCartesianTransport.piFunctor_π]
    exact CoCartesianTransport.exists_isEquivalence_comp (c i).some (T i) (G i) (T' i)
  exact (hT.comp hG).of_isEquivalence α hα

end SSet.InertProjectionLifts
