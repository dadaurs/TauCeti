/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op

/-!
# Right adjoints between stable quasicategories

A right adjoint preserves pullback squares. If its source and target are stable, then it induces an
additive functor of homotopy categories which preserves bicartesian squares.

## Main results

* `CategoryTheory.Bicategory.Adjunction.rightAdjoint_isPullbackSquare`
* `CategoryTheory.Bicategory.Adjunction.rightAdjoint_isBicartesian_map`
* `CategoryTheory.Bicategory.Adjunction.additive_mapHomotopyCategory_rightAdjoint`

## References

* J. Lurie, *Higher Algebra*, §1.1.4.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory SSet SSet.HomotopyCategory

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj in
/-- Left adjoints preserve pushout squares. -/
theorem leftAdjoint_isPushoutSquare {τ : Δ[1] ⊗ Δ[1] ⟶ C.obj} (hτ : IsPushoutSquare τ) :
    IsPushoutSquare (τ ≫ F.hom) :=
  (isPushoutSquare_comp_iff_isColimit _ _).2
    (adj.leftAdjoint_isColimit_map ((isPushoutSquare_iff _).1 hτ))

include adj in
/-- Right adjoints preserve pullback squares. -/
theorem rightAdjoint_isPullbackSquare {τ : Δ[1] ⊗ Δ[1] ⟶ D.obj} (hτ : IsPullbackSquare τ) :
    IsPullbackSquare (τ ≫ G.hom) := by
  obtain ⟨adj'⟩ := QCat.nonempty_adjunction_op adj
  rw [square.isPullbackSquare_iff_isPushoutSquare_op] at hτ ⊢
  rw [Functor.map_comp, ← Category.assoc]
  exact adj'.leftAdjoint_isPushoutSquare hτ

include adj in
/-- Right adjoints preserve bicartesian squares in homotopy categories. -/
theorem rightAdjoint_isBicartesian_map {W X Y V : D.obj.HomotopyCategory} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ V} {g : Y ⟶ V} (h : IsBicartesian a b f g) :
    IsBicartesian ((SSet.mapHomotopyCategory G.hom).map a) ((SSet.mapHomotopyCategory G.hom).map b)
      ((SSet.mapHomotopyCategory G.hom).map f) ((SSet.mapHomotopyCategory G.hom).map g) :=
  h.map fun _ hτ ↦ adj.rightAdjoint_isPullbackSquare hτ

include adj in
/-- A right adjoint between stable quasicategories induces an additive functor of homotopy
categories. -/
theorem additive_mapHomotopyCategory_rightAdjoint [C.obj.IsStable] [D.obj.IsStable] :
    (SSet.mapHomotopyCategory G.hom).Additive := by
  have := adj.mapHomotopyCategory.rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

end CategoryTheory.Bicategory.Adjunction

end
