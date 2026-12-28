/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MultinerveAxis
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PushforwardHypotheses
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingAction

/-!
# The functors of fibres of the unfurling over correspondences

Let `p : X ⟶ C` be a Cartesian fibration such that the pullback functors along the edges in `I` have
left adjoints which satisfy base change. The fibre over an object `c` of its unfurling over
`corr C I` is equivalent to the fibre of `p` over `c`. Under these equivalences, an edge `f` of `C`
acts by the pullback functor `f^*`, and an edge `f` in `I` also acts by its left adjoint `f_!`.

## Main results

* `SSet.corr.unfurlFiberMap`: the equivalence between the fibres.
* `SSet.HasExceptionalPushforward.isPushforward_contravariantEdge`: the action of a reversed edge.
* `SSet.HasExceptionalPushforward.isPushforward_covariantEdge`: the action of an edge in `I`.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet

variable {X C A : SSet.{u}} [Quasicategory C] {I : Set (C _⦋1⦌)}

namespace corr

lemma base_toTwistedArrow_objEquiv_symm (hI : IsGeometricSetup C I) (c : C _⦋0⦌) :
    base (toTwistedArrow (𝟙 (corr C I))) ((objEquiv hI).symm c) = c := by
  rw [base, diagram_toTwistedArrow]
  exact (objEquiv hI).apply_symm_apply c

/-- The equivalence from the fibre of `p` to the fibre of its unfurling. -/
def unfurlFiberMap (p : X ⟶ C) [InnerFibration p] (hI : IsGeometricSetup C I) (c : C _⦋0⦌) :
    (fiber p c : SSet) ⟶ (fiber (unfurlProj p I) ((objEquiv hI).symm c) : SSet) :=
  unfurling.fiberMapOfEq p _ (base_toTwistedArrow_objEquiv_symm hI c)

/-- The diagrams in the total space given by the comparison of the fibres are constant. -/
lemma twistedArrow_map_unfurlFiberMap_toTotal (p : X ⟶ C) [InnerFibration p]
    (hI : IsGeometricSetup C I) (c : C _⦋0⦌) :
    twistedArrow.map (unfurlFiberMap p hI c ≫ (fiber (unfurlProj p I) _).ι) ≫
      unfurling.toTotal p (toTwistedArrow (𝟙 (corr C I))) =
        twistedArrowFst _ ≫ (fiber p c).ι :=
  unfurling.twistedArrow_map_fiberMapOfEq_toTotal _

lemma isCategoricalEquivalence_unfurlFiberMap (p : X ⟶ C) [InnerFibration p]
    (hI : IsGeometricSetup C I) (c : C _⦋0⦌)
    [Quasicategory (fiber (unfurlProj p I) ((objEquiv hI).symm c) : SSet)] :
    QCat.IsCategoricalEquivalence (X := ⟨(fiber p c : SSet), inferInstance⟩)
      (Y := ⟨(fiber (unfurlProj p I) ((objEquiv hI).symm c) : SSet), inferInstance⟩)
      (ObjectProperty.homMk (unfurlFiberMap p hI c)) :=
  unfurling.isCategoricalEquivalence_fiberMapOfEq _

end corr

open corr

namespace HasExceptionalPushforward

variable {p : X ⟶ C} [CartesianFibration p] (H : HasExceptionalPushforward p I)
  (hI : IsGeometricSetup C I)

include H

/-- A reversed edge acts on the fibres of the unfurling by pullback. -/
theorem isPushforward_contravariantEdge (f : C _⦋1⦌) {u : A ⟶ (fiber p (C.δ 1 f) : SSet)}
    {v : A ⟶ (fiber p (C.δ 0 f) : SSet)}
    (h : IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι)) :
    IsPushforward (unfurlProj p I) (contravariantEdge hI f)
      (v ≫ unfurlFiberMap p hI _ ≫ (fiber _ _).ι) (u ≫ unfurlFiberMap p hI _ ≫ (fiber _ _).ι) :=
  unfurling.isPushforward_of_eq H.isUnfurlable (δ_contravariantEdge hI f 1)
    (δ_contravariantEdge hI f 0) _ _ (e₀ := f) (e₁ := C.σ 0 (C.δ 1 f))
    (by rw [diagram_toTwistedArrow]
        exact (fstLeg_contravariant hI _).trans (opObjEquiv.apply_symm_apply f))
    (by rw [diagram_toTwistedArrow]
        exact (sndLeg_contravariant hI _).trans
          (congrArg (fun e ↦ C.σ 0 (C.δ 1 e)) (opObjEquiv.apply_symm_apply f)))
    h (.refl _ (by simp [fiber.ι_comp]))

/-- An edge in `I` acts on the fibres of the unfurling by pushforward. -/
theorem isPushforward_covariantEdge {f : C _⦋1⦌} (hf : f ∈ I)
    {u : A ⟶ (fiber p (C.δ 1 f) : SSet)} {v : A ⟶ (fiber p (C.δ 0 f) : SSet)}
    (h : IsPushforward p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι)) :
    IsPushforward (unfurlProj p I) (covariantEdge hI hf)
      (u ≫ unfurlFiberMap p hI _ ≫ (fiber _ _).ι) (v ≫ unfurlFiberMap p hI _ ≫ (fiber _ _).ι) :=
  unfurling.isPushforward_of_eq H.isUnfurlable (δ_covariantEdge hI hf 1)
    (δ_covariantEdge hI hf 0) _ _ (e₀ := C.σ 0 (C.δ 1 f)) (e₁ := f)
    (by rw [diagram_toTwistedArrow]; exact fstLeg_covariant _)
    (by rw [diagram_toTwistedArrow]; exact sndLeg_covariant _)
    (.refl _ (by simp [fiber.ι_comp])) h

end HasExceptionalPushforward

end SSet
