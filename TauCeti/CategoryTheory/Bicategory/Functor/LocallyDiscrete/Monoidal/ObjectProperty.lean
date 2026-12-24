/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Monoidal structure on a full subpseudofunctor

Let `F : LocallyDiscrete B ⥤ᵖ Cat` be a monoidal pseudofunctor (`Pseudofunctor.IsMonoidal`): its
values are monoidal categories, its functors `F.map f` are strong monoidal and its composition
isomorphisms are monoidal. Let `P` be a property of objects of the categories `F.obj X` which is
preserved by the functors `F.map f`, and which holds for the unit objects and for the tensor
product of two objects that satisfy it. This file shows that the full subpseudofunctor
`P.fullsubcategory` of the objects that satisfy `P` is monoidal, with the tensor products and the
comparisons of `F`. If the values of `F` are braided or symmetric and the functors `F.map f` are
braided, then so are those of `P.fullsubcategory`.

The case in mind is that of finite locally free or invertible modules inside the pseudofunctor of
all modules on schemes.

## Main results

* `CategoryTheory.Pseudofunctor.ObjectProperty.isMonoidal_fullsubcategory`: `P.fullsubcategory` is
  a monoidal pseudofunctor.
* `CategoryTheory.Pseudofunctor.ObjectProperty.μ_fullsubcategory_map_hom` and its companions for
  `ε`, `η` and `δ`: the comparisons of `P.fullsubcategory.map f` are those of `F.map f`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat}
  [∀ X, MonoidalCategory (F.obj X)] (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
  [∀ X, (P.prop X).IsMonoidal]

/-- The objects of `F.obj X` that satisfy a monoidal property `P` form a monoidal category, with the
tensor product of `F.obj X`. -/
instance monoidalCategoryFullsubcategoryObj (X : LocallyDiscrete B) :
    MonoidalCategory (P.fullsubcategory.obj X) :=
  inferInstanceAs (MonoidalCategory (P.Obj X))

section Monoidal

variable [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]

/-- The restriction of the strong monoidal functor `F.map f` to the objects that satisfy a monoidal
property is strong monoidal. -/
instance monoidalFullsubcategoryMap {X Y : LocallyDiscrete B} (f : X ⟶ Y) :
    (P.fullsubcategory.map f).toFunctor.Monoidal :=
  inferInstanceAs ((P.prop Y).lift ((P.prop X).ι ⋙ (F.map f).toFunctor) _).Monoidal

section Comparison

variable {X Y : LocallyDiscrete B} (f : X ⟶ Y)

/- The functor `(P.fullsubcategory.map f).toFunctor` is by definition the lift of the composite of
the inclusion of `P.Obj X` with `F.map f`, and the comparisons of the inclusion are identities. -/

/-- The unit comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma ε_fullsubcategory_map_hom :
    (ε (P.fullsubcategory.map f).toFunctor).hom = ε (F.map f).toFunctor :=
  ((P.prop Y).lift_ε_hom ((P.prop X).ι ⋙ _) fun M ↦ P.map_obj M.property f).trans <|
    (congrArg (_ ≫ ·) ((F.map f).toFunctor.map_id _)).trans (Category.comp_id _)

/-- The inverse unit comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma η_fullsubcategory_map_hom :
    (η (P.fullsubcategory.map f).toFunctor).hom = η (F.map f).toFunctor :=
  ((P.prop Y).lift_η_hom ((P.prop X).ι ⋙ _) fun M ↦ P.map_obj M.property f).trans <|
    (congrArg (· ≫ _) ((F.map f).toFunctor.map_id _)).trans (Category.id_comp _)

/-- The tensor comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma μ_fullsubcategory_map_hom (M N : P.fullsubcategory.obj X) :
    (μ (P.fullsubcategory.map f).toFunctor M N).hom = μ (F.map f).toFunctor M.obj N.obj :=
  ((P.prop Y).lift_μ_hom ((P.prop X).ι ⋙ _) (fun M ↦ P.map_obj M.property f) M N).trans <|
    (congrArg (_ ≫ ·) ((F.map f).toFunctor.map_id _)).trans (Category.comp_id _)

/-- The inverse tensor comparison of the restriction of `F.map f` is that of `F.map f`. -/
@[simp]
lemma δ_fullsubcategory_map_hom (M N : P.fullsubcategory.obj X) :
    (δ (P.fullsubcategory.map f).toFunctor M N).hom = δ (F.map f).toFunctor M.obj N.obj :=
  ((P.prop Y).lift_δ_hom ((P.prop X).ι ⋙ _) (fun M ↦ P.map_obj M.property f) M N).trans <|
    (congrArg (· ≫ _) ((F.map f).toFunctor.map_id _)).trans (Category.id_comp _)

end Comparison

/-- The full subpseudofunctor of the objects that satisfy a monoidal property is monoidal. -/
instance isMonoidal_fullsubcategory [F.IsMonoidal] : P.fullsubcategory.IsMonoidal where
  isMonoidal_mapComp_hom f g := by
    -- The composition isomorphisms of `P.fullsubcategory` are those of `F` by definition, so both
    -- equations are those for `F`, up to the comparison lemmas above.
    have h := IsMonoidal.isMonoidal_mapComp_hom (F := F) f g
    refine ⟨CategoryTheory.ObjectProperty.hom_ext _ ?_,
      fun M N ↦ CategoryTheory.ObjectProperty.hom_ext _ ?_⟩
    · exact (congrArg (· ≫ _) (P.ε_fullsubcategory_map_hom (f ≫ g))).trans (h.unit.trans
        (congrArg₂ (fun a b ↦ a ≫ (F.map g).toFunctor.map b) (P.ε_fullsubcategory_map_hom g)
          (P.ε_fullsubcategory_map_hom f)).symm)
    · exact (congrArg (· ≫ _) (P.μ_fullsubcategory_map_hom (f ≫ g) M N)).trans
        ((h.tensor M.obj N.obj).trans (congrArg₂ (fun a b ↦ _ ≫ a ≫ (F.map g).toFunctor.map b)
          (P.μ_fullsubcategory_map_hom g _ _) (P.μ_fullsubcategory_map_hom f M N)).symm)

end Monoidal

section Braided

variable [∀ X, BraidedCategory (F.obj X)]

/-- The objects of `F.obj X` that satisfy a monoidal property form a braided category if `F.obj X`
is braided. -/
instance braidedCategoryFullsubcategoryObj (X : LocallyDiscrete B) :
    BraidedCategory (P.fullsubcategory.obj X) :=
  inferInstanceAs (BraidedCategory (P.Obj X))

/-- The restriction of the braided functor `F.map f` to the objects that satisfy a monoidal property
is braided. -/
instance braidedFullsubcategoryMap [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Braided]
    {X Y : LocallyDiscrete B} (f : X ⟶ Y) : (P.fullsubcategory.map f).toFunctor.Braided :=
  inferInstanceAs ((P.prop Y).lift ((P.prop X).ι ⋙ (F.map f).toFunctor) _).Braided

end Braided

/-- The objects of `F.obj X` that satisfy a monoidal property form a symmetric category if `F.obj X`
is symmetric. -/
instance symmetricCategoryFullsubcategoryObj [∀ X, SymmetricCategory (F.obj X)]
    (X : LocallyDiscrete B) : SymmetricCategory (P.fullsubcategory.obj X) :=
  inferInstanceAs (SymmetricCategory (P.Obj X))

end CategoryTheory.Pseudofunctor.ObjectProperty
