/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Effective descent for a local property of objects

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor with effective descent relative to a
presieve `R` on `S`, and let `P` be a property of objects of the fibres of `F` which is stable under
pullback and isomorphism. If an object of `F` over `S` satisfies `P` as soon as its pullbacks along
the arrows of `R` do, then the objects satisfying `P` and all morphisms between them also have
effective descent relative to `R`.

## Main results

* `CategoryTheory.Pseudofunctor.ObjectProperty.isStackFor_fullsubcategory`: effective descent for
  `F` restricts to the full subpseudofunctor `P.fullsubcategory` when `P` is local.

## References

* The Stacks Project, Chapter 8, *Stacks*, Sections 8.3 and 8.4, for effective descent.
-/

public section

universe v' v u' u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- Let `P` be a property of objects of the fibres of `F` stable under pullback and isomorphism. If
`F` has effective descent relative to a presieve `R` on `S`, and `P` holds for an object over `S`
whose pullbacks along the arrows of `R` satisfy `P`, then the full subpseudofunctor of the objects
that satisfy `P` has effective descent relative to `R`. -/
theorem isStackFor_fullsubcategory (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
    [P.IsClosedUnderIsomorphisms] {S : C} {R : Presieve S} (hF : F.IsStackFor R)
    (hP : ∀ M : F.obj (.mk (op S)),
      (∀ ⦃X : C⦄ (f : X ⟶ S), R f → P.prop _ ((F.map f.op.toLoc).toFunctor.obj M)) →
        P.prop _ M) :
    P.fullsubcategory.IsStackFor R := by
  rw [isStackFor_iff] at hF ⊢
  refine P.ι.isEquivalence_toDescentData_of_essImage _
    (fun X ↦ (P.prop (.mk (op X))).fullyFaithfulι) fun M hM ↦
      ⟨⟨M, hP M fun X f hf ↦ ?_⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨N, ⟨e⟩⟩ := hM ⟨Over.mk f, hf⟩
  exact (P.prop _).prop_of_iso e N.property

end CategoryTheory.Pseudofunctor.ObjectProperty
