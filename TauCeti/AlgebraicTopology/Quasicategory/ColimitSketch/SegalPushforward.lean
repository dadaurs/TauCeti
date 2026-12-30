/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits

/-!
# Families of objects over a finite pointed set

Let `q : X ⟶ N(Fin_*)` be a coCartesian fibration which satisfies the Segal condition. A family of
objects of `X` over `⟨n⟩` is determined by its pushforwards along the inert projections
`⟨n⟩ ⟶ ⟨1⟩`. So these determine the pushforwards along all maps out of `⟨n⟩`.

## Main results

* `SSet.IsSegal.equivalentFunctors_of_pushforwards`

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe u

open CategoryTheory TauCeti Limits

namespace SSet

variable {X W : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [CoCartesianFibration q]

/-- **Uniqueness of tensor products.** Two families of objects over `⟨n⟩` with equivalent
pushforwards along the inert projections `⟨n⟩ ⟶ ⟨1⟩` have equivalent pushforwards along every map
`⟨n⟩ ⟶ ⟨m⟩`. -/
theorem IsSegal.equivalentFunctors_of_pushforwards (hq : IsSegal q) {n m : FinPointed.{u}}
    {s s' : W ⟶ X} {g g' : Fin n.len → (W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet))}
    (hg : ∀ i, IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ i)) s (g i))
    (hg' : ∀ i, IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ i)) s' (g' i))
    (hgg' : ∀ i, EquivalentFunctors (g i) (g' i)) (hs : s ≫ q = const n.vertex)
    (hs' : s' ≫ q = const n.vertex) (f : n ⟶ m) {t t' : W ⟶ (fiber q m.vertex : SSet)}
    (ht : IsCoCartesianPushforward q (nerve.edgeMk f) s t)
    (ht' : IsCoCartesianPushforward q (nerve.edgeMk f) s' t') : EquivalentFunctors t t' := by
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  obtain ⟨σ, -, hσ⟩ := strictModel.exists_lift s hs
  obtain ⟨σ', -, hσ'⟩ := strictModel.exists_lift s' hs'
  have h : EquivalentFunctors σ σ' := by
    refine .of_comp_right (strictModel.isCategoricalEquivalence_segal q hq n) ?_
    exact EquivalentFunctors.piObjLift (f := fun i ↦ σ ≫ (strictModel q).map (FinPointed.ρ i))
      (g := fun i ↦ σ' ≫ (strictModel q).map (FinPointed.ρ i)) fun i ↦
        .of_comp_right (strictModel.isCategoricalEquivalence_eval q (.mk 1)) (by
          simpa only [Category.assoc] using
            (hσ _ _ (hg i)).trans ((hgg' i).trans (hσ' _ _ (hg' i)).symm))
  exact (hσ _ _ ht).symm.trans ((h.comp_right _).trans (hσ' _ _ ht'))

end SSet
