/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Bicategory.Adjunction.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.LocallyDiscrete

/-!
# Effective descent is invariant under isomorphisms of families

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and let `f i : X i ⟶ S` and
`f' i : X' i ⟶ S'` be two families of morphisms which are isomorphic: there are isomorphisms
`e : S' ≅ S` and `e' i : X' i ≅ X i` commuting with the `f i` and `f' i`. Then `F` has effective
descent for the first family if and only if it does for the second. No descent condition is
imposed on `F`, and the families need not be covering for any topology.

The equivalence between the two categories of descent data is Mathlib's
`CategoryTheory.Pseudofunctor.DescentData.pullFunctorEquivalence`, and pullback along `e` is an
equivalence from the category over `S` to that over `S'`.

## Main results

* `CategoryTheory.Pseudofunctor.isStackFor_ofArrows_iff_of_iso`: invariance of effective descent
  under isomorphisms of families.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*.
-/

public section

universe t v' v u' u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- **Effective descent is invariant under isomorphisms of families.** If the families
`f i : X i ⟶ S` and `f' i : X' i ⟶ S'` are isomorphic, then `F` has effective descent for one if
and only if it has effective descent for the other. -/
theorem isStackFor_ofArrows_iff_of_iso {ι : Type t} {S S' : C} {X X' : ι → C}
    {f : ∀ i, X i ⟶ S} {f' : ∀ i, X' i ⟶ S'} (e : S' ≅ S) (e' : ∀ i, X' i ≅ X i)
    (w : ∀ i, (e' i).hom ≫ f i = f' i ≫ e.hom) :
    F.IsStackFor (.ofArrows X f) ↔ F.IsStackFor (.ofArrows X' f') := by
  have w' (i : ι) : (e' i).inv ≫ f' i = f i ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, w, Category.assoc, e.hom_inv_id, Category.comp_id]
  let E := DescentData.pullFunctorEquivalence (f := f) (f' := f') F e (α := fun i ↦ i)
    (p' := fun i ↦ (e' i).hom) w (β := fun i ↦ i) (q' := fun i ↦ (e' i).inv) w'
  have : (F.map e.hom.op.toLoc).toFunctor.IsEquivalence :=
    (F.mapEquivalence e.op.toLocEquivalence).toEquivalence.isEquivalence_functor
  -- Pulling back an object and forming its canonical descent datum commute.
  have h : F.toDescentData f ⋙ E.functor ≅
      (F.map e.hom.op.toLoc).toFunctor ⋙ F.toDescentData f' :=
    DescentData.toDescentDataCompPullFunctorIso F w
  rw [isStackFor_ofArrows_iff, isStackFor_ofArrows_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := (Functor.isEquivalence_iff_of_iso h).1 inferInstance
    exact Functor.isEquivalence_of_comp_left (F.map e.hom.op.toLoc).toFunctor _
  · have := (Functor.isEquivalence_iff_of_iso h).2 inferInstance
    exact Functor.isEquivalence_of_comp_right _ E.functor

end CategoryTheory.Pseudofunctor
