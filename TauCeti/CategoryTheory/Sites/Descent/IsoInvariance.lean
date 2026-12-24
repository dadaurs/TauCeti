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
# Descent is invariant under isomorphisms of families

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and let `f i : X i ⟶ S` and
`f' i : X' i ⟶ S'` be two families of morphisms which are isomorphic: there are isomorphisms
`e : S' ≅ S` and `e' i : X' i ≅ X i` commuting with the `f i` and `f' i`. Then `F` satisfies
descent of morphisms, respectively has effective descent, for the first family if and only if it
does for the second. No descent condition is imposed on `F`, and the families need not be covering
for any topology.

The equivalence between the two categories of descent data is Mathlib's
`CategoryTheory.Pseudofunctor.DescentData.pullFunctorEquivalence`, and pullback along `e` is an
equivalence from the category over `S` to that over `S'`.

## Main results

* `CategoryTheory.Pseudofunctor.isStackFor_ofArrows_iff_of_iso`: invariance of effective descent
  under isomorphisms of families.
* `CategoryTheory.Pseudofunctor.isPrestackFor_ofArrows_iff_of_iso`: the same for descent of
  morphisms.
* `CategoryTheory.Pseudofunctor.IsPrestackFor.singleton_of_isIso`,
  `CategoryTheory.Pseudofunctor.IsStackFor.singleton_of_isIso`: the two statements relative to a
  single morphism, for isomorphic arrows.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*.
-/

public section

universe t v' v u' u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- Isomorphic families have equivalent categories of descent data, compatibly with pullback along
the isomorphism of the bases, which is an equivalence as well. -/
private theorem exists_equivalence_descentData_of_iso {ι : Type t} {S S' : C} {X X' : ι → C}
    {f : ∀ i, X i ⟶ S} {f' : ∀ i, X' i ⟶ S'} (e : S' ≅ S) (e' : ∀ i, X' i ≅ X i)
    (w : ∀ i, (e' i).hom ≫ f i = f' i ≫ e.hom) :
    ∃ (E : F.DescentData f ≌ F.DescentData f'),
      (F.map e.hom.op.toLoc).toFunctor.IsEquivalence ∧ Nonempty (F.toDescentData f ⋙ E.functor ≅
        (F.map e.hom.op.toLoc).toFunctor ⋙ F.toDescentData f') := by
  have w' (i : ι) : (e' i).inv ≫ f' i = f i ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, w, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact ⟨DescentData.pullFunctorEquivalence (f := f) (f' := f') F e (α := fun i ↦ i)
    (p' := fun i ↦ (e' i).hom) w (β := fun i ↦ i) (q' := fun i ↦ (e' i).inv) w',
    (F.mapEquivalence e.op.toLocEquivalence).toEquivalence.isEquivalence_functor,
    ⟨DescentData.toDescentDataCompPullFunctorIso F w⟩⟩

/-- **Descent of morphisms is invariant under isomorphisms of families.** If the families
`f i : X i ⟶ S` and `f' i : X' i ⟶ S'` are isomorphic, then `F` satisfies descent of morphisms for
one if and only if it does for the other. -/
theorem isPrestackFor_ofArrows_iff_of_iso {ι : Type t} {S S' : C} {X X' : ι → C}
    {f : ∀ i, X i ⟶ S} {f' : ∀ i, X' i ⟶ S'} (e : S' ≅ S) (e' : ∀ i, X' i ≅ X i)
    (w : ∀ i, (e' i).hom ≫ f i = f' i ≫ e.hom) :
    F.IsPrestackFor (.ofArrows X f) ↔ F.IsPrestackFor (.ofArrows X' f') := by
  obtain ⟨E, _, ⟨h⟩⟩ := F.exists_equivalence_descentData_of_iso e e' w
  rw [isPrestackFor_ofArrows_iff, isPrestackFor_ofArrows_iff]
  refine ⟨fun ⟨hf⟩ ↦ ⟨?_⟩, fun ⟨hf'⟩ ↦ ⟨?_⟩⟩
  · -- Precompose with a quasi-inverse of the pullback along `e`.
    let G := (F.map e.hom.op.toLoc).toFunctor.asEquivalence
    exact (((Functor.FullyFaithful.ofFullyFaithful G.inverse).comp
      ((hf.comp E.fullyFaithfulFunctor).ofIso h))).ofIso
        (G.invFunIdAssoc (F.toDescentData f'))
  · exact (((Functor.FullyFaithful.ofFullyFaithful _).comp hf').ofIso h.symm).ofCompFaithful

/-- **Effective descent is invariant under isomorphisms of families.** If the families
`f i : X i ⟶ S` and `f' i : X' i ⟶ S'` are isomorphic, then `F` has effective descent for one if
and only if it has effective descent for the other. -/
theorem isStackFor_ofArrows_iff_of_iso {ι : Type t} {S S' : C} {X X' : ι → C}
    {f : ∀ i, X i ⟶ S} {f' : ∀ i, X' i ⟶ S'} (e : S' ≅ S) (e' : ∀ i, X' i ≅ X i)
    (w : ∀ i, (e' i).hom ≫ f i = f' i ≫ e.hom) :
    F.IsStackFor (.ofArrows X f) ↔ F.IsStackFor (.ofArrows X' f') := by
  obtain ⟨E, _, ⟨h⟩⟩ := F.exists_equivalence_descentData_of_iso e e' w
  rw [isStackFor_ofArrows_iff, isStackFor_ofArrows_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := (Functor.isEquivalence_iff_of_iso h).1 inferInstance
    exact Functor.isEquivalence_of_comp_left (F.map e.hom.op.toLoc).toFunctor _
  · have := (Functor.isEquivalence_iff_of_iso h).2 inferInstance
    exact Functor.isEquivalence_of_comp_right _ E.functor

variable {F} {Y Y' S S' : C} {g : Y ⟶ S} {g' : Y' ⟶ S'}

/-- **Descent of morphisms relative to a morphism is invariant under isomorphisms of arrows.** If
the arrows `g : Y ⟶ S` and `g' : Y' ⟶ S'` are isomorphic and `F` satisfies descent of morphisms
relative to `g'`, then it does relative to `g`. -/
theorem IsPrestackFor.singleton_of_isIso (a : S' ⟶ S) (b : Y' ⟶ Y) [IsIso a] [IsIso b]
    (w : b ≫ g = g' ≫ a) (h : F.IsPrestackFor (Presieve.singleton g')) :
    F.IsPrestackFor (Presieve.singleton g) := by
  rw [← Presieve.ofArrows_pUnit.{0}] at h ⊢
  exact (F.isPrestackFor_ofArrows_iff_of_iso (asIso a) (fun _ ↦ asIso b) fun _ ↦ w).2 h

/-- **Effective descent relative to a morphism is invariant under isomorphisms of arrows.** If
the arrows `g : Y ⟶ S` and `g' : Y' ⟶ S'` are isomorphic and `F` has effective descent relative to
`g'`, then it has effective descent relative to `g`. -/
theorem IsStackFor.singleton_of_isIso (a : S' ⟶ S) (b : Y' ⟶ Y) [IsIso a] [IsIso b]
    (w : b ≫ g = g' ≫ a) (h : F.IsStackFor (Presieve.singleton g')) :
    F.IsStackFor (Presieve.singleton g) := by
  rw [← Presieve.ofArrows_pUnit.{0}] at h ⊢
  exact (F.isStackFor_ofArrows_iff_of_iso (asIso a) (fun _ ↦ asIso b) fun _ ↦ w).2 h

end CategoryTheory.Pseudofunctor
