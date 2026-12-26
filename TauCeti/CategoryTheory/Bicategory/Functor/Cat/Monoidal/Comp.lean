/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal.NatTrans

/-!
# Restriction of a monoidal pseudofunctor

Let `F : B ⥤ᵖ Cat` be a monoidal pseudofunctor (`Pseudofunctor.IsMonoidal`) and let `G : A ⥤ᵖ B` be
a pseudofunctor, for instance the one between locally discrete bicategories attached to a functor of
categories. Then `G.comp F`, with values `F.obj (G.obj X)` and functors `F.map (G.map f)`, is a
monoidal pseudofunctor for the tensor products and the comparisons of `F`. Its values are braided,
symmetric or right rigid and its functors are braided if those of `F` are.
-/

public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A B : Type*} [Bicategory A] [Bicategory B] (G : A ⥤ᵖ B) (F : B ⥤ᵖ Cat)
  [∀ X, MonoidalCategory (F.obj X)]

/-- The values of `G.comp F` are values of `F`, with their tensor product. -/
instance monoidalCategoryCompObj (X : A) : MonoidalCategory ((G.comp F).obj X) :=
  inferInstanceAs (MonoidalCategory (F.obj (G.obj X)))

/-- The values of `G.comp F` are braided if those of `F` are. -/
instance braidedCategoryCompObj [∀ X, BraidedCategory (F.obj X)] (X : A) :
    BraidedCategory ((G.comp F).obj X) :=
  inferInstanceAs (BraidedCategory (F.obj (G.obj X)))

/-- The values of `G.comp F` are symmetric if those of `F` are. -/
instance symmetricCategoryCompObj [∀ X, SymmetricCategory (F.obj X)] (X : A) :
    SymmetricCategory ((G.comp F).obj X) :=
  inferInstanceAs (SymmetricCategory (F.obj (G.obj X)))

/-- The values of `G.comp F` are right rigid if those of `F` are. -/
instance rightRigidCategoryCompObj [∀ X, RightRigidCategory (F.obj X)] (X : A) :
    RightRigidCategory ((G.comp F).obj X) :=
  inferInstanceAs (RightRigidCategory (F.obj (G.obj X)))

/-- The functors of `G.comp F` are functors of `F`, with their tensor comparisons. -/
instance monoidalCompMap [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]
    {X Y : A} (f : X ⟶ Y) : ((G.comp F).map f).toFunctor.Monoidal :=
  inferInstanceAs (F.map (G.map f)).toFunctor.Monoidal

/-- The functors of `G.comp F` are braided if those of `F` are. -/
instance braidedCompMap [∀ X, BraidedCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Braided] {X Y : A} (f : X ⟶ Y) :
    ((G.comp F).map f).toFunctor.Braided :=
  inferInstanceAs (F.map (G.map f)).toFunctor.Braided

/-- The restriction of a monoidal pseudofunctor is monoidal. -/
instance isMonoidal_comp [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal] :
    (G.comp F).IsMonoidal :=
  -- The coherence isomorphisms of `G.comp F` are composites of `F.map₂` at those of `G` with those
  -- of `F`, by definition.
  .of_natTrans
    (fun X ↦
      have := F.isMonoidal_mapId_hom (G.obj X)
      inferInstanceAs (NatTrans.IsMonoidal (F₂ := 𝟭 (F.obj (G.obj X)))
        ((F.map₂ (G.mapId X).hom).toNatTrans ≫ (F.mapId (G.obj X)).hom.toNatTrans)))
    (fun f g ↦
      have := F.isMonoidal_mapComp_hom (G.map f) (G.map g)
      inferInstanceAs (NatTrans.IsMonoidal
        (F₂ := (F.map (G.map f)).toFunctor ⋙ (F.map (G.map g)).toFunctor)
        ((F.map₂ (G.mapComp f g).hom).toNatTrans ≫
          (F.mapComp (G.map f) (G.map g)).hom.toNatTrans)))
    fun η ↦ inferInstanceAs (NatTrans.IsMonoidal (F.map₂ (G.map₂ η)).toNatTrans)

end CategoryTheory.Pseudofunctor
