/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Natural transformations and simplicial nerves

A natural transformation of functors from a category to a simplicial category gives a homotopy of
the maps from the nerve to the simplicial nerve.

## Main results

* `CategoryTheory.exists_homotopy_nerveToSimplicialNerve`.
-/

public section

universe v u

open CategoryTheory Simplicial Opposite SSet SimplicialNerve

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {L : Type (max u v)} [SmallCategory L]

/-- **The homotopy given by a natural transformation.** Its component at an object `l` is the edge
of the simplicial nerve given by `θ.app l`. -/
theorem exists_homotopy_nerveToSimplicialNerve {F G : L ⥤ C} (θ : F ⟶ G) :
    ∃ H : SSet.Homotopy (nerveToSimplicialNerve F) (nerveToSimplicialNerve G), ∀ l : L,
      (H.component (nerveEquiv.symm l)).edge = (edgeMk (θ.app l)).edge := by
  let U : C ⥤ AsSmall.{max u v} C := AsSmall.up
  let θ' : F ⋙ U ⟶ G ⋙ U := Functor.whiskerRight θ U
  refine ⟨θ'.nerveHomotopy.postcomp (nerveToSimplicialNerve AsSmall.down), fun l ↦ ?_⟩
  refine (congrArg Edge.edge (Homotopy.component_postcomp _ _ _)).trans ?_
  refine (Edge.map_edge _ _).trans ((congrArg _ ((Homotopy.component_edge _ _).trans
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv_lift_const_id _))))).trans ?_)
  refine (congrArg _ ((θ'.nerveHomotopy_h_app_verticalEdge l).trans (nerve.edgeMk_edge _))).trans ?_
  exact nerveToSimplicialNerve_app_mk₁ _ _

end CategoryTheory
