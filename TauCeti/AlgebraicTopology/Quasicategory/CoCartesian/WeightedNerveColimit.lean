/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Pushforward
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# Colimits in the unstraightening of a diagram of quasicategories

Let `Φ` be a diagram of quasicategories whose values have colimits of a shape `K`, preserved by the
transition functors. Then these colimits are also colimits in the total quasicategory, the weighted
nerve of `Φ`. So the projection of the weighted nerve has fibrewise colimits of shape `K`.

## Main results

* `CategoryTheory.Functor.weightedNerve.isColimitCocone_comp_ι`
* `CategoryTheory.Functor.weightedNerve.HasStrictColimits.hasFiberwiseColimits_π`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.1.10 and Corollary 4.3.1.11.
-/

public section

universe u

open CategoryTheory SSet Simplicial Opposite TauCeti

namespace CategoryTheory.Functor.weightedNerve

variable {B : Type u} [SmallCategory B] {Φ : B ⥤ SSet.{u}} [∀ b, Quasicategory (Φ.obj b)]
  {K : SSet.{u}} [K.IsConnected]

/-- A colimit cocone in a value of the diagram that is preserved by the transition functors is a
colimit cocone in the weighted nerve. -/
theorem isColimitCocone_comp_ι {b : B} {φ : join K Δ[0] ⟶ Φ.obj b}
    (h : ∀ {b' : B} (f : b ⟶ b'), IsColimitCocone (φ ≫ Φ.map f)) :
    IsColimitCocone (φ ≫ ι Φ b) := by
  have : Quasicategory (weightedNerve Φ) := quasicategory_of_innerFibration (π Φ)
  rw [← fiberIso_inv_ι, ← Category.assoc]
  refine isColimitCocone_comp_fiber_ι _ fun c e ψ hψ ↦ ?_
  obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have hq (c : (nerve B) _⦋0⦌) : Quasicategory (fiber (π Φ) c : SSet) := inferInstance
  have := hq (nerveEquiv.symm b')
  refine (EquivalentFunctors.isColimitCocone_iff
    (((transport Φ f).isCoCartesianPushforward _).equivalentFunctors hψ)).1 ?_
  have he : (φ ≫ (fiberIso Φ b).inv) ≫ (transport Φ f).functor =
      (φ ≫ Φ.map f) ≫ (fiberIso Φ b').inv := by
    rw [transport_functor, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  rw [he]
  exact ((@QCat.IsCategoricalEquivalence.of_isIso ⟨Φ.obj b', inferInstance⟩
    ⟨fiber (π Φ) (nerveEquiv.symm b'), inferInstance⟩ (ObjectProperty.homMk (fiberIso Φ b').inv)
      ⟨ObjectProperty.homMk (fiberIso Φ b').hom,
        ObjectProperty.hom_ext _ (fiberIso Φ b').inv_hom_id,
        ObjectProperty.hom_ext _ (fiberIso Φ b').hom_inv_id⟩).isColimitCocone_comp_iff _).2 (h f)

variable (Φ K) in
omit [K.IsConnected] [∀ b, Quasicategory (Φ.obj b)] in
/-- The values of a diagram have colimits of a shape, and the transition functors preserve them. -/
structure HasStrictColimits : Prop where
  /-- The values have colimits. -/
  exists_isColimitCocone (b : B) (d : K ⟶ Φ.obj b) :
    ∃ φ : join K Δ[0] ⟶ Φ.obj b, join.inl _ _ ≫ φ = d ∧ IsColimitCocone φ
  /-- The transition functors preserve colimits. -/
  isColimitCocone_comp_map {b b' : B} (f : b ⟶ b') {φ : join K Δ[0] ⟶ Φ.obj b} :
    IsColimitCocone φ → IsColimitCocone (φ ≫ Φ.map f)

/-- **Fibrewise colimits in the weighted nerve** exist, if the values of the diagram have colimits
and the transition functors preserve them. -/
theorem HasStrictColimits.hasFiberwiseColimits_π (h : HasStrictColimits Φ K) :
    HasFiberwiseColimits K (π Φ) := by
  refine hasFiberwiseColimits_iff.2 fun c d hd ↦ ?_
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨φ, hφ, hφ'⟩ := h.exists_isColimitCocone b (fiber.lift d _ _ hd ≫ (fiberIso Φ b).hom)
  refine ⟨φ ≫ ι Φ b, ?_, isColimitCocone_comp_ι fun f ↦ h.isColimitCocone_comp_map f hφ', ?_⟩
  · rw [reassoc_of% hφ, fiberIso_hom_ι]
    exact fiber.lift_ι _ _ _ _
  · rw [Category.assoc, ι_π]
    exact comp_const _ _

end CategoryTheory.Functor.weightedNerve

end
