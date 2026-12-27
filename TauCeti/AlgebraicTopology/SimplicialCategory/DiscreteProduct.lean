/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory

/-!
# The product of a category and a simplicial category

Let `B` be a category and `C` a simplicial category. We regard `B` as a simplicial category with
discrete mapping simplicial sets and form its product with `C`. An object is a pair `(b, c)`, and the
mapping simplicial set from `(b, c)` to `(b', c')` is the product of the discrete simplicial set on
`b ⟶ b'` with the mapping simplicial set from `c` to `c'`.

## Main definitions

* `CategoryTheory.SimplicialCategory.DiscreteProduct B C`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe v u u'

namespace CategoryTheory.SimplicialCategory

/-- The product of a category `B`, with discrete mapping simplicial sets, and a simplicial
category `C`. -/
@[ext]
structure DiscreteProduct (B : Type u') (C : Type u) where
  /-- The component in the category `B`. -/
  base : B
  /-- The component in the simplicial category `C`. -/
  obj : C

namespace DiscreteProduct

variable {B : Type u'} [Category.{v} B] {C : Type u} [Category.{v} C]

/-- Morphisms of the product are pairs of morphisms. -/
@[ext]
structure Hom (X Y : DiscreteProduct B C) : Type v where
  /-- The component in `B`. -/
  base : X.base ⟶ Y.base
  /-- The component in `C`. -/
  hom : X.obj ⟶ Y.obj

@[simps]
instance : Category (DiscreteProduct B C) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _⟩
  comp f g := ⟨f.base ≫ g.base, f.hom ≫ g.hom⟩

@[ext]
lemma hom_ext {X Y : DiscreteProduct B C} {f g : X ⟶ Y} (h₁ : f.base = g.base)
    (h₂ : f.hom = g.hom) : f = g :=
  Hom.ext h₁ h₂

variable [SimplicialCategory C]

/-- The mapping simplicial sets of the product. -/
abbrev mapping (X Y : DiscreteProduct B C) : SSet.{v} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (X.base ⟶ Y.base) ⊗ sHom X.obj Y.obj

/-- Composition in the product. -/
@[expose]
def mappingComp (X Y Z : DiscreteProduct B C) : mapping X Y ⊗ mapping Y Z ⟶ mapping X Z where
  app n := ↾fun x ↦ (x.1.1 ≫ x.2.1, (sHomComp X.obj Y.obj Z.obj).app n (x.1.2, x.2.2))
  naturality m n f := by
    ext x
    refine Prod.ext rfl ?_
    exact NatTrans.naturality_apply (sHomComp X.obj Y.obj Z.obj) f
      ((x.1.2, x.2.2) : (sHom X.obj Y.obj ⊗ sHom Y.obj Z.obj : SSet).obj m)

noncomputable instance : EnrichedCategory SSet.{v} (DiscreteProduct B C) where
  Hom := mapping
  id X := { app n := ↾fun _ ↦ (𝟙 X.base, (eId SSet X.obj).app n PUnit.unit)
            naturality m n f := by
              ext x
              refine Prod.ext rfl ?_
              exact NatTrans.naturality_apply (eId SSet X.obj) f PUnit.unit }
  comp := mappingComp
  id_comp X Y := by
    ext n x
    · exact Category.id_comp x.1
    · exact (congrArg (fun φ ↦ φ.app n x.2) (e_id_comp SSet X.obj Y.obj))
  comp_id X Y := by
    ext n x
    · exact Category.comp_id x.1
    · exact (congrArg (fun φ ↦ φ.app n x.2) (e_comp_id SSet X.obj Y.obj))
  assoc W X Y Z := by
    ext n x
    · exact Category.assoc x.1.1 x.2.1.1 x.2.2.1
    · exact congrArg (fun φ ↦ φ.app n (x.1.2, (x.2.1.2, x.2.2.2)))
        (e_assoc SSet W.obj X.obj Y.obj Z.obj)

lemma eComp_app (X Y Z : DiscreteProduct B C) {n : SimplexCategoryᵒᵖ} (x : (mapping X Y).obj n)
    (y : (mapping Y Z).obj n) : (eComp SSet X Y Z).app n (x, y) =
      (x.1 ≫ y.1, (sHomComp X.obj Y.obj Z.obj).app n (x.2, y.2)) :=
  rfl

lemma eId_app (X : DiscreteProduct B C) (n : SimplexCategoryᵒᵖ) :
    (eId SSet X).app n PUnit.unit = (𝟙 X.base, (eId SSet X.obj).app n PUnit.unit) :=
  rfl

/-- Morphisms of the product are the vertices of the mapping simplicial sets. -/
def vertexEquiv (X Y : DiscreteProduct B C) : (X ⟶ Y) ≃ (mapping X Y) _⦋0⦌ where
  toFun f := (f.base, homEquiv' _ _ f.hom)
  invFun x := ⟨x.1, (homEquiv' _ _).symm x.2⟩
  left_inv _ := hom_ext rfl (Equiv.symm_apply_apply _ _)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply _ _)

noncomputable instance : SimplicialCategory (DiscreteProduct B C) where
  homEquiv {X Y} := (vertexEquiv X Y).trans (SSet.unitHomEquiv _).symm
  homEquiv_id X := by
    apply (SSet.unitHomEquiv _).injective
    refine (Equiv.apply_symm_apply (SSet.unitHomEquiv _) _).trans ?_
    exact Prod.ext rfl (congrArg (SSet.unitHomEquiv _) (eHomEquiv_id SSet X.obj))
  homEquiv_comp {X Y Z} f g := by
    apply (SSet.unitHomEquiv _).injective
    refine (Equiv.apply_symm_apply (SSet.unitHomEquiv _) _).trans ?_
    refine .trans ?_ (congrArg₂ (fun x y ↦ (mappingComp X Y Z).app (op ⦋0⦌) (x, y))
      ((SSet.unitHomEquiv _).apply_symm_apply (vertexEquiv X Y f)).symm
      ((SSet.unitHomEquiv _).apply_symm_apply (vertexEquiv Y Z g)).symm)
    exact Prod.ext rfl (homEquiv'_comp f.hom g.hom)

lemma sHom_eq (X Y : DiscreteProduct B C) : sHom X Y = mapping X Y := rfl

lemma homEquiv'_apply {X Y : DiscreteProduct B C} (f : X ⟶ Y) :
    homEquiv' X Y f = (f.base, homEquiv' _ _ f.hom) :=
  (SSet.unitHomEquiv _).apply_symm_apply _

variable (B C) in
/-- The projection to the category `B`. -/
@[expose, simps]
def π : DiscreteProduct B C ⥤ B where
  obj X := X.base
  map f := f.base

end DiscreteProduct

end CategoryTheory.SimplicialCategory

end
