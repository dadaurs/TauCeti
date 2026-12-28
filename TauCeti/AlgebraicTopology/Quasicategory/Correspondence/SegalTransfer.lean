/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardFamily
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Action
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesianDual
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MultinerveAxis
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalTransfer
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforwardAction

/-!
# The Segal condition for fibrations over correspondences

Let `p : X ⟶ C` be a Cartesian fibration and `π` a coCartesian fibration over the correspondences in
`C`, with equivalences between the fibres of `p` and `π` which identify pullback along an edge `f`
of `C` with pushforward along the reversed correspondence. Then the Segal condition for the dual of
`p` along a family of reversed edges implies the one for `π`.

## Main statements

* `SSet.corr.isSegalAlong_of_coCartesianDual`: the transfer of the Segal condition.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace SSet.corr

variable {C X Y : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)} {p : X ⟶ C}
  [CartesianFibration p] (hE : IsGeometricSetup C E) {π : Y ⟶ corr C E} [CoCartesianFibration π]
  {e : ∀ c : C _⦋0⦌, (fiber p c : SSet) ⟶ (fiber π ((objEquiv hE).symm c) : SSet)}

omit [CartesianFibration p] [CoCartesianFibration π] in
/-- The compatibility of a family of maps of fibres with pullback, for an edge with given
endpoints. -/
private lemma isPushforward_edge
    (he' : ∀ {A : SSet.{u}} (f : C _⦋1⦌) (u : A ⟶ (fiber p (C.δ 1 f) : SSet))
      (v : A ⟶ (fiber p (C.δ 0 f) : SSet)),
      IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
        IsPushforward π (contravariantEdge hE f) (v ≫ e _ ≫ (fiber π _).ι)
          (u ≫ e _ ≫ (fiber π _).ι))
    {x y : C _⦋0⦌} (f : C.Edge x y) {A : SSet.{u}} (u : A ⟶ (fiber p x : SSet))
    (v : A ⟶ (fiber p y : SSet))
    (h : IsPullbackFamily p f.edge (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι)) :
    IsPushforward π (spanEdge hE (.backward hE f)).edge (v ≫ e _ ≫ (fiber π _).ι)
      (u ≫ e _ ≫ (fiber π _).ι) := by
  rw [spanEdge_backward_edge]
  obtain ⟨f, rfl, rfl⟩ := f
  exact he' f u v h

/-- **The Segal condition can be transferred to a fibration over the correspondences** with
equivalent fibres and the same pullback functors. -/
theorem isSegalAlong_of_coCartesianDual
    (he : ∀ c, QCat.IsCategoricalEquivalence (X := ⟨(fiber p c : SSet), inferInstance⟩)
      (Y := ⟨(fiber π ((objEquiv hE).symm c) : SSet), inferInstance⟩) (ObjectProperty.homMk (e c)))
    (he' : ∀ {A : SSet.{u}} (f : C _⦋1⦌) (u : A ⟶ (fiber p (C.δ 1 f) : SSet))
      (v : A ⟶ (fiber p (C.δ 0 f) : SSet)),
      IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
        IsPushforward π (contravariantEdge hE f) (v ≫ e _ ≫ (fiber π _).ι)
          (u ≫ e _ ≫ (fiber π _).ι))
    {ι : Type v} [Finite ι] {a : C _⦋0⦌} {r : ι → C _⦋0⦌} (f : ∀ i, C.Edge (r i) a)
    (h : IsSegalFamily (coCartesianDual.proj p) (opObjEquiv.symm a)
      fun i ↦ opObjEquiv.symm (f i).edge) :
    IsSegalAlong π fun i ↦ spanEdge hE (.backward hE (f i)) := by
  have H := hasExceptionalPushforward_core p
  have hK := isGeometricSetup_core (C := C)
  have := H.coCartesianFibration_unfurlProj
  choose u hu using fun i ↦ CartesianFibration.exists_fiberMap p (f i)
  -- The Segal condition for the unfurling over the correspondences with trivial second leg.
  have h₁ : IsSegalAlong (unfurlProj p (C.core.obj (op ⦋1⦌))) fun i ↦
      spanEdge hK (.backward hK (f i)) :=
    (h.map_of_isPullback (coCartesianDual.isPullback_proj hK p)).isSegalAlong _
      ((objEquiv hK).injective
        ((obj_contravariant hK _).trans (obj_vertex hK).symm)) fun i ↦ spanEdge_backward_edge hK _
  -- It says that the pullback functors of `p` exhibit the fibre over `a` as a product.
  have h₂ := (isSegalAlong_iff_isCategoricalEquivalence_piLift
    (Z := ⟨(fiber p a : SSet), inferInstance⟩)
    (W := fun i ↦ ⟨(fiber p (r i) : SSet), inferInstance⟩) (u := u)
    (isCategoricalEquivalence_unfurlFiberMap p hK a)
    (fun i ↦ isCategoricalEquivalence_unfurlFiberMap p hK (r i)) fun i ↦
      isPushforward_edge hK (H.isPushforward_contravariantEdge hK) (f i) (u i) (𝟙 _) (hu i)).1 h₁
  exact (isSegalAlong_iff_isCategoricalEquivalence_piLift (he a) (fun i ↦ he (r i))
    fun i ↦ isPushforward_edge hE he' (f i) (u i) (𝟙 _) (hu i)).2 h₂

end SSet.corr
