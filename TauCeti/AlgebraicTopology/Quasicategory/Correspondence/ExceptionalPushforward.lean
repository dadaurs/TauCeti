/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PushforwardHypotheses
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingFibration

/-!
# The unfurling over the correspondences

Let `p : X ⟶ C` be a Cartesian fibration, classifying a functor `c ↦ D(c)` with pullback functors
`f^*`, and let `I` be a class of edges of `C`. Suppose that `f^*` has a left adjoint `f_!` for `f`
in `I`, and that these satisfy base change (`SSet.HasExceptionalPushforward p I`). Then Barwick's
unfurling of `p` is a coCartesian fibration over the correspondences in `C` whose second leg is in
`I` (`SSet.HasExceptionalPushforward.coCartesianFibration_unfurlProj`). It classifies the functor on
correspondences which is given by `c ↦ D(c)` on objects and by `f_! g^*` on the correspondence with
legs `g` and `f`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

open corr

variable {X C : SSet.{u}} {p : X ⟶ C} {I : Set (C _⦋1⦌)}

/-- If the pullback functors along the edges in `I` have left adjoints which satisfy base change,
the unfurling over the correspondences satisfies the conditions `SSet.IsUnfurlable`. -/
lemma HasExceptionalPushforward.isUnfurlable [CartesianFibration p]
    (H : HasExceptionalPushforward p I) :
    IsUnfurlable p (toTwistedArrow (𝟙 (corr C I))) where
  exists_isCartesian_lift t x hx := by
    obtain ⟨y, f, hf, he⟩ := CartesianFibration.exists_isCartesian_lift (p := p) (y := x)
      ((Edge.mk' _).ofEq rfl hx.symm)
    exact ⟨f.edge, f.tgt_eq, he, hf.of_edge_eq rfl⟩
  exists_isCoCartesian_lift t x hx := by
    obtain ⟨y, f, he, hf⟩ := H.exists_isCoCartesian_lift (Edge.mk' _) (by
      rw [Edge.mk'_edge, diagram_toTwistedArrow]
      have := t.property.mem (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) 2 (by decide)
      rw [yonedaEquiv_comp] at this
      convert! this using 1
      exact congrArg _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))) x hx
    exact ⟨f.edge, f.src_eq, he, hf.of_edge_eq rfl⟩
  pushforward t := by
    rw [diagram_toTwistedArrow]
    refine H.baseChange (t.property.cartesian _ _ _) ?_
    have := t.property.mem (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) 2 (by decide)
    rw [yonedaEquiv_comp] at this
    rw [edgeFst_box_one_edge]
    convert! this using 1
    exact congrArg _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

/-- **Barwick's unfurling theorem.** Let `p : X ⟶ C` be a Cartesian fibration over a quasicategory
such that the pullback functors along the edges in `I` have left adjoints satisfying base change.
Then the unfurling of `p` is a coCartesian fibration over the correspondences in `C` whose second
leg is in `I`. -/
theorem HasExceptionalPushforward.coCartesianFibration_unfurlProj [Quasicategory C]
    [CartesianFibration p] (H : HasExceptionalPushforward p I) :
    CoCartesianFibration (unfurlProj p I) :=
  H.isUnfurlable.coCartesianFibration_proj

end SSet
