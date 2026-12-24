/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Inclusions between full subpseudofunctors

Let `F` be a pseudofunctor to `Cat`. A property `P` of objects of the categories `F.obj X` that is
preserved by the functors `F.map f` gives the pseudofunctor `P.fullsubcategory` of the objects
that satisfy `P`, with its inclusion `P.ι` into `F`. If `P` implies a second such property `Q`,
then `P.fullsubcategory` is included in `Q.fullsubcategory`.

## Main definitions

* `CategoryTheory.Pseudofunctor.ObjectProperty.ιOfLE`: the inclusion of `P.fullsubcategory` in
  `Q.fullsubcategory` when `P` implies `Q`. Its components are the fully faithful functors
  `CategoryTheory.ObjectProperty.ιOfLE`.
-/

public section

universe w v v' u u'

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {B : Type u} [Bicategory.{w, v} B] {F : Pseudofunctor B Cat.{v', u'}}
  {P Q : F.ObjectProperty} [P.IsClosedUnderMapObj] [Q.IsClosedUnderMapObj]

/-- The inclusion of `P.fullsubcategory` in `Q.fullsubcategory` when the property `P` implies the
property `Q`. Its naturality isomorphisms are identities. -/
-- The components are exposed: full faithfulness is checked on them.
@[expose, simps]
def ιOfLE (h : ∀ X, P.prop X ≤ Q.prop X) :
    StrongTrans P.fullsubcategory Q.fullsubcategory where
  app X := Cat.Hom.ofFunctor (CategoryTheory.ObjectProperty.ιOfLE (h X))
  naturality _ := Iso.refl _
  -- After forgetting the properties, the axioms are those of the inclusion of
  -- `P.fullsubcategory` in `F`.
  naturality_naturality η := by
    ext M
    apply CategoryTheory.ObjectProperty.hom_ext
    exact congr($((ι P).naturality_naturality η).toNatTrans.app M)
  naturality_id X := by
    ext M
    apply CategoryTheory.ObjectProperty.hom_ext
    exact congr($((ι P).naturality_id X).toNatTrans.app M)
  naturality_comp f g := by
    ext M
    apply CategoryTheory.ObjectProperty.hom_ext
    exact congr($((ι P).naturality_comp f g).toNatTrans.app M)

end CategoryTheory.Pseudofunctor.ObjectProperty
