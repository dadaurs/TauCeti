/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal.Basic

/-!
# Restriction of a monoidal pseudofunctor

Let `F : LocallyDiscrete B ⥤ᵖ Cat` be a monoidal pseudofunctor (`Pseudofunctor.IsMonoidal`) and let
`G : LocallyDiscrete A ⥤ᵖ LocallyDiscrete B` be a pseudofunctor, for instance the one attached to a
functor `A ⥤ B`. Then `G.comp F`, with values `F.obj (G.obj X)` and functors `F.map (G.map f)`, is a
monoidal pseudofunctor for the tensor products and the comparisons of `F`. Its values are braided,
symmetric or right rigid and its functors are braided if those of `F` are.
-/

public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A B : Type*} [Category* A] [Category* B] (G : LocallyDiscrete A ⥤ᵖ LocallyDiscrete B)
  (F : LocallyDiscrete B ⥤ᵖ Cat) [∀ X, MonoidalCategory (F.obj X)]

/-- The values of `G.comp F` are values of `F`, with their tensor product. -/
instance monoidalCategoryCompObj (X : LocallyDiscrete A) : MonoidalCategory ((G.comp F).obj X) :=
  inferInstanceAs (MonoidalCategory (F.obj (G.obj X)))

/-- The values of `G.comp F` are braided if those of `F` are. -/
instance braidedCategoryCompObj [∀ X, BraidedCategory (F.obj X)] (X : LocallyDiscrete A) :
    BraidedCategory ((G.comp F).obj X) :=
  inferInstanceAs (BraidedCategory (F.obj (G.obj X)))

/-- The values of `G.comp F` are symmetric if those of `F` are. -/
instance symmetricCategoryCompObj [∀ X, SymmetricCategory (F.obj X)] (X : LocallyDiscrete A) :
    SymmetricCategory ((G.comp F).obj X) :=
  inferInstanceAs (SymmetricCategory (F.obj (G.obj X)))

/-- The values of `G.comp F` are right rigid if those of `F` are. -/
instance rightRigidCategoryCompObj [∀ X, RightRigidCategory (F.obj X)] (X : LocallyDiscrete A) :
    RightRigidCategory ((G.comp F).obj X) :=
  inferInstanceAs (RightRigidCategory (F.obj (G.obj X)))

/-- The functors of `G.comp F` are functors of `F`, with their tensor comparisons. -/
instance monoidalCompMap [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]
    {X Y : LocallyDiscrete A} (f : X ⟶ Y) : ((G.comp F).map f).toFunctor.Monoidal :=
  inferInstanceAs (F.map (G.map f)).toFunctor.Monoidal

/-- The functors of `G.comp F` are braided if those of `F` are. -/
instance braidedCompMap [∀ X, BraidedCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Braided] {X Y : LocallyDiscrete A} (f : X ⟶ Y) :
    ((G.comp F).map f).toFunctor.Braided :=
  inferInstanceAs (F.map (G.map f)).toFunctor.Braided

/-- The restriction of a monoidal pseudofunctor is monoidal. -/
instance isMonoidal_comp [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal] :
    (G.comp F).IsMonoidal where
  isMonoidal_mapComp_hom f g := by
    -- A 2-morphism of `LocallyDiscrete B` is an equality of morphisms.
    have key {h : G.obj _ ⟶ G.obj _} (φ : h ⟶ G.map f ≫ G.map g) :
        NatTrans.IsMonoidal (F₂ := (F.map (G.map f)).toFunctor ⋙ (F.map (G.map g)).toFunctor)
          (F.map₂ φ ≫ (F.mapComp (G.map f) (G.map g)).hom).toNatTrans := by
      obtain rfl := LocallyDiscrete.eq_of_hom φ
      obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
      simpa using IsMonoidal.isMonoidal_mapComp_hom (F := F) (G.map f) (G.map g)
    exact key (G.mapComp f g).hom

end CategoryTheory.Pseudofunctor
