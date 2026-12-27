/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# The internal hom as a simplicial functor

For a simplicial set `A` the internal hom `Y ↦ Fun(A, Y)` is a simplicial functor from the
simplicial category of simplicial sets to itself. On mapping spaces it is adjoint to the
composition.

## Main definitions

* `SSet.ihomEnriched A`: the simplicial functor `Fun(A, -)`.

## Main results

* `SSet.curry_comp_pre_curry`: for a map `k : A ⊗ T ⟶ E`, the action of `Fun(A, -)` on
  `Fun(E, Y)` followed by restriction along `T ⟶ Fun(A, E)` is restriction along `k`, up to
  currying.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

/-- The composition in the simplicial category of simplicial sets is the composition of internal
homs. -/
lemma eComp_eq_comp (X Y Z : SSet.{u}) : eComp SSet X Y Z = MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  refine Eq.trans ?_ (uncurry_curry _).symm
  ext n ⟨x, f, g⟩
  rfl

/-- The simplicial functor `Fun(A, -)`. -/
@[expose, simps]
noncomputable def ihomEnriched (A : SSet.{u}) : EnrichedFunctor SSet.{u} SSet.{u} SSet.{u} where
  obj X := (ihom A).obj X
  map X Y := curry (MonoidalClosed.comp A X Y)
  map_id X := by
    rw [← eComp_eq_comp]
    apply uncurry_injective
    ext n ⟨a, _⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet A X) n) a
  map_comp X Y Z := by
    rw [← eComp_eq_comp, ← eComp_eq_comp, ← eComp_eq_comp]
    apply uncurry_injective
    ext n ⟨a, x, y⟩
    rfl

/-- For a map `k : A ⊗ T ⟶ E`, the action of `Fun(A, -)` on `Fun(E, Y)` followed by restriction
along the map `T ⟶ Fun(A, E)` is restriction along `k`, up to currying. -/
@[reassoc]
lemma curry_comp_pre_curry {A T E : SSet.{u}} (Y : SSet.{u}) (k : A ⊗ T ⟶ E) :
    curry (MonoidalClosed.comp A E Y) ≫ (pre (curry k)).app ((ihom A).obj Y) =
      (pre k).app Y ≫ ihomCurry A T Y := by
  rw [← eComp_eq_comp]
  apply uncurry_injective
  apply uncurry_injective
  ext n ⟨a, x, y⟩
  rfl

end SSet

end
