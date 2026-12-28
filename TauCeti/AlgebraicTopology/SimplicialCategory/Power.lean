/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Elementwise
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory

/-!
# Powers of simplicial categories

Let `C` be a simplicial category and `J` a type. The families of objects of `C` indexed by `J` form
a simplicial category, whose mapping simplicial sets are the products of those of `C`. Its
simplicial nerve is the product of copies of the simplicial nerve of `C`.

## Main definitions and results

* `CategoryTheory.SimplicialCategory.Power J C`: the simplicial category of families.
* `CategoryTheory.SimplicialCategory.Power.eval j`: the evaluation functors.
* `CategoryTheory.SimplicialCategory.Power.nerveIso`: the simplicial nerve of a power.
-/

public section

universe v u

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SSet SimplicialNerve

namespace CategoryTheory.SimplicialCategory

/-- The families of objects of `C` indexed by `J`. -/
@[ext]
structure Power (J : Type) (C : Type u) where
  /-- The object with the given index. -/
  obj : J → C

namespace Power

variable {J : Type} {C : Type u} [Category.{v} C] [SimplicialCategory C]

instance : Category (Power J C) where
  Hom X Y := ∀ j, X.obj j ⟶ Y.obj j
  id X j := 𝟙 (X.obj j)
  comp f g j := f j ≫ g j

/-- The mapping simplicial sets are the products of those of `C`. -/
abbrev mapping (X Y : Power J C) : SSet.{v} := piObj fun j ↦ sHom (X.obj j) (Y.obj j)

noncomputable instance : EnrichedCategory SSet.{v} (Power J C) where
  Hom := mapping
  id X := piObj.lift fun j ↦ eId SSet (X.obj j)
  comp X Y Z := piObj.lift fun j ↦
    (piObj.proj _ j ⊗ₘ piObj.proj _ j) ≫ eComp SSet (X.obj j) (Y.obj j) (Z.obj j)
  id_comp X Y := by
    ext j n x
    exact congrArg (fun φ ↦ φ.app n (x j)) (e_id_comp SSet (X.obj j) (Y.obj j))
  comp_id X Y := by
    ext j n x
    exact congrArg (fun φ ↦ φ.app n (x j)) (e_comp_id SSet (X.obj j) (Y.obj j))
  assoc W X Y Z := by
    ext j n x
    exact congrArg (fun φ ↦ φ.app n (x.1 j, (x.2.1 j, x.2.2 j)))
      (e_assoc SSet (W.obj j) (X.obj j) (Y.obj j) (Z.obj j))

/-- Morphisms are the vertices of the mapping simplicial sets. -/
def vertexEquiv (X Y : Power J C) : (X ⟶ Y) ≃ (mapping X Y) _⦋0⦌ where
  toFun f j := homEquiv' _ _ (f j)
  invFun x j := (homEquiv' _ _).symm (x j)
  left_inv _ := funext fun _ ↦ Equiv.symm_apply_apply _ _
  right_inv _ := funext fun _ ↦ Equiv.apply_symm_apply _ _

noncomputable instance : SimplicialCategory (Power J C) where
  homEquiv {X Y} := (vertexEquiv X Y).trans (SSet.unitHomEquiv _).symm
  homEquiv_id X := by
    apply (SSet.unitHomEquiv _).injective
    refine (Equiv.apply_symm_apply (SSet.unitHomEquiv _) _).trans ?_
    exact funext fun j ↦ congrArg (SSet.unitHomEquiv _) (eHomEquiv_id SSet (X.obj j))
  homEquiv_comp {X Y Z} f g := by
    apply (SSet.unitHomEquiv _).injective
    refine (Equiv.apply_symm_apply (SSet.unitHomEquiv _) _).trans ?_
    refine .trans ?_ (congrArg₂ (fun x y ↦ (eComp SSet X Y Z).app (op ⦋0⦌) (x, y))
      ((SSet.unitHomEquiv _).apply_symm_apply (vertexEquiv X Y f)).symm
      ((SSet.unitHomEquiv _).apply_symm_apply (vertexEquiv Y Z g)).symm)
    exact funext fun j ↦ homEquiv'_comp (f j) (g j)

lemma sHom_eq (X Y : Power J C) : sHom X Y = mapping X Y := rfl

instance [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] (X Y : Power J C) : KanComplex (X ⟶[SSet] Y) := by
  have (j : J) : KanComplex (sHom (X.obj j) (Y.obj j)) :=
    inferInstanceAs (KanComplex (X.obj j ⟶[SSet] Y.obj j))
  exact inferInstanceAs (KanComplex (mapping X Y))

/-- The evaluation functors. -/
@[expose, simps]
noncomputable def eval (j : J) : EnrichedFunctor SSet.{v} (Power J C) C where
  obj X := X.obj j
  map _ _ := piObj.proj _ j
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The functor to a power given by its components. -/
@[expose, simps]
noncomputable def lift {D : Type*} [EnrichedCategory SSet.{v} D]
    (F : J → EnrichedFunctor SSet.{v} D C) : EnrichedFunctor SSet.{v} D (Power J C) where
  obj d := ⟨fun j ↦ (F j).obj d⟩
  map d d' := piObj.lift fun j ↦ (F j).map d d'
  map_id d := piObj.hom_ext fun j ↦ (F j).map_id d
  map_comp d d' d'' := piObj.hom_ext fun j ↦ (F j).map_comp d d' d''

variable (J C) in
/-- The simplicial nerve of a power is the product of copies of the simplicial nerve. -/
@[expose]
noncomputable def nerveIso : SimplicialNerve (Power J C) ≅ piObj fun _ : J ↦ SimplicialNerve C where
  hom := piObj.lift fun j ↦ simplicialNerveMap (eval j)
  inv := { app n := ↾fun x ↦ lift x }

end Power

end CategoryTheory.SimplicialCategory

end
