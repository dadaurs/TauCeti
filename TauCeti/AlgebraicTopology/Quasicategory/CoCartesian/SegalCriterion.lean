/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Lifts
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Product

/-!
# A criterion for the Segal condition

Let `p : X ⟶ S` be a coCartesian fibration, `C` a simplicial set which contracts onto a vertex `v₀`,
with edges `e i : v₀ ⟶ v i`, and let `φ : C ⟶ S` be a map. If the coCartesian lifts of `φ` are
determined by their values at the vertices `v i`, then `p` satisfies the Segal condition along the
edges `φ(e i)`.

## Main results

* `SSet.isSegalAlong_of_rlp_eval`.

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X S C : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} [CoCartesianFibration p]

/-- **The Segal condition by coCartesian lifts of cones.** If the evaluation of the coCartesian lifts
of `φ` at the vertices `v i` is a trivial fibration to the product of the fibres, then `p` satisfies
the Segal condition along the edges `φ(e i)`. -/
theorem isSegalAlong_of_rlp_eval {v₀ : C _⦋0⦌} (c : C ⊗ Δ[1] ⟶ C) (hc₀ : ι₀ ≫ c = const v₀)
    (hc₁ : ι₁ ≫ c = 𝟙 _) (hc : lift (const v₀) (𝟙 Δ[1]) ≫ c = const v₀) {J : Type u}
    {v : J → C _⦋0⦌} (e : ∀ i, Edge v₀ (v i)) (φ : C ⟶ S)
    (h : (monomorphisms SSet.{u}).rlp (Pi.lift fun i ↦ coCartesianLifts.eval p (v i) rfl :
      (coCartesianLifts p φ : SSet) ⟶ ∏ᶜ fun i ↦ (fiber p (φ.app _ (v i)) : SSet))) :
    IsSegalAlong p fun i ↦ (e i).map φ := by
  let T (i : J) : CoCartesianTransport p ((e i).map φ) :=
    (CoCartesianFibration.exists_transport p _).some
  refine (isSegalAlong_iff_isCategoricalEquivalence_piFunctor T).2 ?_
  have h₀ : QCat.IsCategoricalEquivalence (X := ⟨coCartesianLifts p φ, inferInstance⟩)
      (Y := ⟨fiber p (φ.app _ v₀), inferInstance⟩)
      (ObjectProperty.homMk (coCartesianLifts.eval p v₀ rfl)) :=
    .of_rlp_monomorphisms (coCartesianLifts.rlp_eval c hc₀ hc₁ hc _)
  have hET : EquivalentFunctors (Pi.lift fun i ↦ coCartesianLifts.eval p (v i) rfl :
      (coCartesianLifts p φ : SSet) ⟶ ∏ᶜ fun i ↦ (fiber p (φ.app _ (v i)) : SSet))
      (coCartesianLifts.eval p v₀ rfl ≫ CoCartesianTransport.piFunctor T) := by
    refine .symm (EquivalentFunctors.iff_exists_edge.2
      (exists_isEquivalence_of_forall_comp_π fun i ↦ ?_))
    rw [Category.assoc, CoCartesianTransport.piFunctor_π, Pi.lift_comp_π]
    exact coCartesianLifts.exists_isEquivalence_eval (e i) rfl _ _ (T i)
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 hET
  have h₁ : QCat.IsCategoricalEquivalence (X := ⟨coCartesianLifts p φ, inferInstance⟩)
      (Y := ⟨∏ᶜ fun i ↦ (fiber p (φ.app _ (v i)) : SSet), inferInstance⟩)
      (ObjectProperty.homMk (Pi.lift fun i ↦ coCartesianLifts.eval p (v i) rfl)) :=
    .of_rlp_monomorphisms h
  exact h₀.of_comp_left (h₁.of_isEquivalence α hα)

end SSet
