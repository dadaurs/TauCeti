/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Cocones as functors on a category with an added terminal object

A cocone on a functor `F : C ⥤ D` is the same as an extension of `F` to the category
`WithTerminal C`.

## Main definitions

* `CategoryTheory.WithTerminal.toCocone`: the cocone given by a functor on `WithTerminal C`.
* `CategoryTheory.WithTerminal.ofCocone`: the functor on `WithTerminal C` given by a cocone.
-/

@[expose] public section

namespace CategoryTheory.WithTerminal

open Limits

variable {C D : Type*} [Category* C] [Category* D]

/-- The cocone on the restriction to `C` of a functor on `WithTerminal C`. -/
@[simps]
def toCocone (F : WithTerminal C ⥤ D) : Cocone (incl ⋙ F) where
  pt := F.obj star
  ι :=
    { app X := F.map (homFrom X)
      naturality X Y f := by
        refine (F.map_comp _ _).symm.trans ?_
        exact (F.congr_map (starTerminal.hom_ext _ _)).trans (Category.comp_id _).symm }

/-- The functor on `WithTerminal C` given by a cocone. -/
def ofCocone {F : C ⥤ D} (c : Cocone F) : WithTerminal C ⥤ D :=
  lift F c.ι.app fun _ _ f ↦ c.w f

/-- The cocone given by `ofCocone c` is a colimit cocone if `c` is. -/
def isColimitToCoconeOfCocone {F : C ⥤ D} {c : Cocone F} (hc : IsColimit c) :
    IsColimit (toCocone (ofCocone c)) :=
  hc

end CategoryTheory.WithTerminal
