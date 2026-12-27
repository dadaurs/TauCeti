/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
import TauCeti.AlgebraicTopology.SimplicialCategory.CopresheafLimit
import TauCeti.AlgebraicTopology.SimplicialNerve.Terminal
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration

/-!
# Initial objects of the simplicial nerve

An object `S` of a simplicial category `C` is initial in the simplicial nerve `N(C)` if all the
mapping simplicial sets `Hom(S, Y)` are contractible Kan complexes. We apply the lifting theorem for
simplicial nerves to a constant simplicial functor on `C`.

## Main results

* `CategoryTheory.SimplicialNerve.isInitialVertex_of_rlp`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.12.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite MorphismProperty SSet

universe v u

namespace CategoryTheory.SimplicialNerve

open SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The constant simplicial functor at the cone point of a collage. -/
private noncomputable def constCone (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    EnrichedFunctor SSet.{v} C (Collage (point C)) where
  obj _ := Collage.conePt (point C)
  map X Y := toUnit (X ⟶[SSet] Y)
  map_id _ := toUnit_unique _ _
  map_comp _ _ _ := toUnit_unique _ _

/-- **Initial objects of the simplicial nerve.** An object is initial in the simplicial nerve if
its mapping simplicial sets are contractible Kan complexes. -/
theorem isInitialVertex_of_rlp {S : C}
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp (toUnit (S ⟶[SSet] Y))) :
    (SimplicialNerve C).IsInitialVertex ((vertexEquiv C).symm S) := by
  rw [isInitialVertex_iff]
  intro n t ht
  let y := (vertexEquiv (Collage (point C))).symm (Collage.conePt (point C))
  have w : t ≫ simplicialNerveMap (constCone C) = ∂Δ[n + 1].ι ≫ SSet.const y := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    have hy (i) : (((∂Δ[n + 1].ι ≫ SSet.const y).app m x :) :
        EnrichedFunctor SSet.{v} _ _).obj i = Collage.conePt (point C) := by
      refine .trans ?_ (Equiv.apply_symm_apply (vertexEquiv (Collage (point C))) _)
      rw [vertexEquiv_apply]
      exact map_apply_obj _ _ y i
    refine SimplicialThickening.ext_of_isTerminal (F := (((t ≫
      simplicialNerveMap (constCone C)).app m x :) : EnrichedFunctor SSet.{v} _ _)) (fun i ↦ ?_)
      fun i j _ ↦ ?_
    · refine Eq.trans ?_ (hy i).symm
      rw [NatTrans.comp_app]
      exact congrArg (fun G ↦ G.obj i) (simplicialNerveMap_app (constCone C) m (t.app m x))
    · rw [hy, hy]
      exact isTerminalTensorUnit
  obtain ⟨l, hl, -⟩ := exists_lift_boundary_of_endpoints (constCone C) w (by
    rw [ht, Equiv.apply_symm_apply]
    exact h _)
  exact ⟨l, hl.symm⟩

end CategoryTheory.SimplicialNerve
