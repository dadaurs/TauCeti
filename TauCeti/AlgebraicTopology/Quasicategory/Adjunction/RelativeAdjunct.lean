/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative

/-!
# Adjuncts for relative adjunctions

Let `F` be a relative left adjoint of `G`. We describe the bijection between the homotopy classes of
edges `c ⟶ G d` and `F c ⟶ d` in terms of the unit and the counit.

## Main results

* `SSet.RelativeAdjunction.homMk_map_left_comp_counit_eq_iff`: the two descriptions of adjuncts.
* `SSet.RelativeAdjunction.hom_ext_of_map_left_comp_counit`: the injectivity.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.RelativeAdjunction

open HomotopyCategory

variable {C D S : SSet.{u}} {p : C ⟶ S} {q : D ⟶ S} (A : RelativeAdjunction p q)
  [C.Quasicategory] [D.Quasicategory] (h : ∀ c, IsIso (A.zigzag c))

include h

/-- Maps to values of the right adjoint are determined by their adjuncts. -/
theorem hom_ext_of_map_left_comp_counit {c : C _⦋0⦌} {d : D _⦋0⦌}
    {f f' : HomotopyCategory.mk c ⟶ HomotopyCategory.mk (A.right.app _ d)}
    (hf : (mapHomotopyCategory A.left).map f ≫ homMk (A.counit.component d) =
      (mapHomotopyCategory A.left).map f' ≫ homMk (A.counit.component d)) : f = f' := by
  let adj : mapHomotopyCategory A.left ⊣ mapHomotopyCategory A.right :=
    (A.adjunction h).mapHomotopyCategory
  have hε := A.mapHomotopyCategory_adjunction_counit_app h d
  refine (adj.homEquiv (.mk c) (.mk d)).symm.injective ?_
  exact ((adj.homEquiv_counit _ _ _).trans (congrArg (_ ≫ ·) hε)).trans
    (hf.trans ((adj.homEquiv_counit _ _ _).trans (congrArg (_ ≫ ·) hε)).symm)

/-- The two descriptions of the adjunct of an edge. -/
theorem homMk_map_left_comp_counit_eq_iff {c : C _⦋0⦌} {d : D _⦋0⦌}
    (f : Edge c (A.right.app _ d)) (g : Edge (A.left.app _ c) d) :
    homMk (f.map A.left) ≫ homMk (A.counit.component d) = homMk g ↔
      homMk (A.unit.component c) ≫ homMk (g.map A.right) = homMk f := by
  let adj : mapHomotopyCategory A.left ⊣ mapHomotopyCategory A.right :=
    (A.adjunction h).mapHomotopyCategory
  have hε := A.mapHomotopyCategory_adjunction_counit_app h d
  have hη := A.mapHomotopyCategory_adjunction_unit_app h c
  have h₁ : (adj.homEquiv (.mk c) (.mk d)).symm (homMk f) =
      homMk (f.map A.left) ≫ homMk (A.counit.component d) :=
    (adj.homEquiv_counit _ _ _).trans (congrArg (_ ≫ ·) hε)
  have h₂ : adj.homEquiv (.mk c) (.mk d) (homMk g) =
      homMk (A.unit.component c) ≫ homMk (g.map A.right) :=
    (adj.homEquiv_unit _ _ _).trans (congrArg (· ≫ _) hη)
  exact (Eq.congr h₁.symm rfl).trans ((Equiv.symm_apply_eq _).trans
    (eq_comm.trans (Eq.congr h₂ rfl)))

end SSet.RelativeAdjunction
