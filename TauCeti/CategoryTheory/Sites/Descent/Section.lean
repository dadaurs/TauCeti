/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

import TauCeti.CategoryTheory.Sites.Descent.IsStack

/-!
# Descent data over a base on which the family has a section

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, `f i : X i ⟶ S` a family of morphisms
and `D` a descent datum for `F` relative to `f`. The datum `D` is *effective* if it lies in the
essential image of `F.toDescentData f`, which in general it need not do. This file shows that `D`
becomes effective after restriction along any morphism `v : V ⟶ S` that factors through a member
of the family, that is, such that `v = t ≫ f i` for some `t : V ⟶ X i`. Equivalently, the base
change of `f i` along `v` has a section.

The restriction of `D` is taken with Mathlib's `DescentData.pullFunctor`: it is a descent datum
relative to an arbitrary family `g j : W j ⟶ V` equipped with morphisms `p j : W j ⟶ X (α j)`
over `v`. No assumption is made on `F`, on the family `f` or on the family `g`.

For a prestack, effectiveness of a descent datum may be checked locally on the base
(`DescentData.essImage_toDescentData_of_pullFunctor`). The result of this file settles the
members of a cover of the base that factor through a member of `f`.

## Main results

* `CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_pullFunctor_obj`: the
  restriction of an effective descent datum is effective.
* `CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_pullFunctor_obj_of_comp_eq`:
  the restriction of a descent datum relative to `f` along a morphism that factors through some
  `f i` is effective.

## Implementation notes

A descent datum relative to the family consisting of the identity of `V` is effective, as this
family generates the maximal sieve. The restriction of `D` to an arbitrary family `g` over `V` is
isomorphic to the restriction of `D` first along `t` to the identity of `V` and then to `g`, so it
is the restriction of an effective descent datum.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*.
* Angelo Vistoli, *Notes on Grothendieck topologies, fibered categories and descent theory*,
  Section 4.1.
-/

public section

universe t t' v' v u' u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.DescentData

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {S : C} {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S} {V : C} {v : V ⟶ S}
  {ι' : Type t'} {W : ι' → C} {g : ∀ j, W j ⟶ V} {α : ι' → ι} {p : ∀ j, W j ⟶ X (α j)}

/-- **Restriction preserves effective descent data.** If a descent datum `D` relative to a family
`f i : X i ⟶ S` is in the essential image of `F.toDescentData f`, then its restriction along
`v : V ⟶ S` to a family `g j : W j ⟶ V` with morphisms `p j : W j ⟶ X (α j)` over `v` is in the
essential image of `F.toDescentData g`. -/
theorem essImage_toDescentData_pullFunctor_obj (w : ∀ j, p j ≫ f (α j) = g j ≫ v)
    {D : F.DescentData f} (hD : (F.toDescentData f).essImage D) :
    (F.toDescentData g).essImage ((pullFunctor F w).obj D) :=
  ⟨_, ⟨((toDescentDataCompPullFunctorIso F w).app hD.witness).symm ≪≫
    (pullFunctor F w).mapIso hD.getIso⟩⟩

/-- **A descent datum is effective after restriction along a morphism through the family.** Let
`D` be a descent datum relative to a family `f i : X i ⟶ S` and `v : V ⟶ S` a morphism that
factors through some `f i`. Then the restriction of `D` to any family `g j : W j ⟶ V` with
morphisms `p j : W j ⟶ X (α j)` over `v` is in the essential image of `F.toDescentData g`. -/
theorem essImage_toDescentData_pullFunctor_obj_of_comp_eq (D : F.DescentData f) {i : ι}
    (t : V ⟶ X i) (ht : t ≫ f i = v) (w : ∀ j, p j ≫ f (α j) = g j ≫ v) :
    (F.toDescentData g).essImage ((pullFunctor F w).obj D) := by
  -- Every descent datum relative to the family consisting of the identity of `V` is effective.
  have : (F.toDescentData (fun _ : PUnit.{1} ↦ 𝟙 V)).IsEquivalence :=
    (isStackFor_ofArrows_iff F _).1 ((F.isStackFor_iff_of_sieve_eq
      ((Sieve.generate_of_contains_isSplitEpi (𝟙 V) (Presieve.ofArrows.mk PUnit.unit)).trans
        Sieve.generate_top.symm)).2 (F.isStackFor_top V))
  -- Restrict `D` along `t` to this family, and from there to the family `g`.
  have w₁ (_ : PUnit.{1}) : t ≫ f i = 𝟙 V ≫ v := by rw [ht, Category.id_comp]
  have w₂ (j : ι') : (g j ≫ t) ≫ f i = g j ≫ v := by rw [Category.assoc, ht]
  exact Functor.essImage.ofIso
    ((pullFunctorCompIso F w₁ (fun _ ↦ rfl) v).app D ≪≫ (pullFunctorIso F w₂ w).app D)
    (essImage_toDescentData_pullFunctor_obj (p := g) (α := fun _ ↦ PUnit.unit) (fun _ ↦ rfl)
      (Functor.EssSurj.mem_essImage _ ((pullFunctor F w₁).obj D)))

end CategoryTheory.Pseudofunctor.DescentData
