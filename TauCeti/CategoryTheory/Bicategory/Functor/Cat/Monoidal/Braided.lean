/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal

/-!
# Braidings on a full subpseudofunctor

Let `F` be a pseudofunctor to `Cat` with monoidal categories `F.obj X` and strong monoidal functors
`F.map f`, and let `P` be a monoidal property of objects of the categories `F.obj X` which is
preserved by the functors `F.map f`. By `TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal`,
the values and the functors of the full subpseudofunctor `P.fullsubcategory` are monoidal. If the
values of `F` are braided or symmetric and the functors `F.map f` are braided, then so are those of
`P.fullsubcategory`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {B : Type*} [Bicategory B] {F : B ⥤ᵖ Cat} [∀ X, MonoidalCategory (F.obj X)]
  (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
  [∀ X, CategoryTheory.ObjectProperty.IsMonoidal (P.prop X)]

section Braided

variable [∀ X, BraidedCategory (F.obj X)]

/-- The objects of `F.obj X` that satisfy a monoidal property form a braided category if `F.obj X`
is braided. -/
instance braidedCategoryFullsubcategoryObj (X : B) : BraidedCategory (P.fullsubcategory.obj X) :=
  inferInstanceAs (BraidedCategory (P.prop X).FullSubcategory)

/-- The restriction of the braided functor `F.map f` to the objects that satisfy a monoidal property
is braided. -/
instance braidedFullsubcategoryMap [∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor.Braided]
    {X Y : B} (f : X ⟶ Y) : (P.fullsubcategory.map f).toFunctor.Braided where
  toMonoidal := P.monoidalFullsubcategoryMap f
  -- `P.fullsubcategory.map f` is this lift by definition, with the same tensor comparisons.
  braided := Functor.LaxBraided.braided (F := (P.prop Y).lift ((P.prop X).ι ⋙ (F.map f).toFunctor)
    fun M ↦ P.map_obj M.property f)

end Braided

/-- The objects of `F.obj X` that satisfy a monoidal property form a symmetric category if `F.obj X`
is symmetric. -/
instance symmetricCategoryFullsubcategoryObj [∀ X, SymmetricCategory (F.obj X)] (X : B) :
    SymmetricCategory (P.fullsubcategory.obj X) :=
  inferInstanceAs (SymmetricCategory (P.prop X).FullSubcategory)

end CategoryTheory.Pseudofunctor.ObjectProperty
