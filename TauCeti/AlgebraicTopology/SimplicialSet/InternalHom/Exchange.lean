/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

/-!
# The exchange isomorphism of iterated internal Homs

For simplicial sets, the isomorphism `Fun(Y, Fun(K, Z)) ≅ Fun(K, Fun(Y, Z))`, which is
`CategoryTheory.MonoidalClosed.ihomCompIhomIso`, exchanges the evaluations at vertices of `K` and
`Y`.

## Main results

* `SSet.ihomCompIhomIso_hom_app_evalAt_evalAt`
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {K Y Z : SSet.{u}}

/-- The isomorphism `Fun(Y, Fun(K, Z)) ≅ Fun(K, Fun(Y, Z))` exchanges the evaluations at vertices of
`K` and `Y`. -/
@[reassoc]
lemma ihomCompIhomIso_hom_app_evalAt_evalAt (x : K _⦋0⦌) (y : Y _⦋0⦌) :
    dsimp% (ihomCompIhomIso K Y).hom.app Z ≫ evalAt x _ ≫ evalAt y Z =
      evalAt y _ ≫ evalAt x Z := by
  rw [ihomCompIhomIso_hom_app]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ evalAt y Z) (curry_evalAt x _)).trans ?_)
  rw [← curry_natural_left, curry_evalAt]
  have h : lift (const y) (𝟙 _) ≫ Y ◁ lift (const x) (𝟙 ((ihom Y).obj ((ihom K).obj Z))) ≫
      (α_ Y K _).inv ≫ (β_ Y K).hom ▷ _ ≫ (α_ K Y _).hom =
        lift (const x) (lift (const y) (𝟙 _)) := by
    ext : 1 <;> [skip; ext : 1] <;> simp
  rw [reassoc_of% h]
  refine (lift_whiskerLeft_assoc _ _ _ _).trans ?_
  rw [evalAt_eq x, comp_lift_assoc, Category.comp_id, comp_const]
  exact congrArg (lift (const x) · ≫ _) (evalAt_eq y _).symm

end SSet
