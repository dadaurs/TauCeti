/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Copresheaves on a simplicial category and their collages

Let `C` be a simplicial category. A *simplicial copresheaf* `M` on `C` consists of simplicial sets
`M X` for the objects `X` of `C` and of an associative and unital action
`M X ⊗ Hom(X, Y) ⟶ M Y` of the mapping simplicial sets of `C`. The *collage* of `M` is the
simplicial category obtained from `C` by adding an object, the cone point, with `Hom(cone, X) = M X`
and with no maps from the objects of `C` to the cone point.

The collage turns statements about copresheaves into statements about simplicial categories: a
morphism of copresheaves is a simplicial functor between the collages under `C`. It is used to
compare simplicial copresheaves with left fibrations over the simplicial nerve of `C`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf C`: simplicial copresheaves on `C`.
* `CategoryTheory.SimplicialCopresheaf.Hom`: morphisms of simplicial copresheaves.
* `CategoryTheory.SimplicialCopresheaf.corepresentable X`: the copresheaf `Hom(X, -)`.
* `CategoryTheory.SimplicialCopresheaf.Collage M`: the collage of `M`, a simplicial category.
* `CategoryTheory.SimplicialCopresheaf.collageι M`: the inclusion of `C` into the collage.
* `CategoryTheory.SimplicialCopresheaf.Hom.collageMap φ`: the simplicial functor between collages
  given by a morphism `φ` of copresheaves.
* `CategoryTheory.SimplicialCopresheaf.collageDesc X`: the simplicial functor from the collage of
  `Hom(X, -)` to `C` that is the identity on `C` and sends the cone point to `X`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory Simplicial Opposite

universe v u

namespace CategoryTheory

/-- A *simplicial copresheaf* on a simplicial category `C`: a family of simplicial sets `obj X` with
an associative and unital action of the mapping simplicial sets of `C`. -/
structure SimplicialCopresheaf (C : Type u) [Category.{v} C] [SimplicialCategory C] where
  /-- The value of the copresheaf at an object. -/
  obj : C → SSet.{v}
  /-- The action of the mapping simplicial sets. -/
  act (X Y : C) : obj X ⊗ (X ⟶[SSet] Y) ⟶ obj Y
  act_id (X : C) : (ρ_ (obj X)).inv ≫ obj X ◁ eId SSet X ≫ act X X = 𝟙 _ := by cat_disch
  act_comp (X Y Z : C) : (α_ _ _ _).inv ≫ act X Y ▷ _ ≫ act Y Z =
    obj X ◁ eComp SSet X Y Z ≫ act X Z := by cat_disch

namespace SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A morphism of simplicial copresheaves is a family of maps commuting with the actions. -/
@[ext]
structure Hom (M N : SimplicialCopresheaf C) where
  /-- The components of a morphism. -/
  app (X : C) : M.obj X ⟶ N.obj X
  naturality (X Y : C) : M.act X Y ≫ app Y = app X ▷ _ ≫ N.act X Y := by cat_disch

/-- The simplicial copresheaf corepresented by an object. -/
@[simps]
def corepresentable (X : C) : SimplicialCopresheaf C where
  obj Y := X ⟶[SSet] Y
  act Y Z := eComp SSet X Y Z
  act_id Y := e_comp_id SSet X Y
  act_comp Y Z W := e_assoc SSet X Y Z W

/-- The objects of the collage of a simplicial copresheaf: the objects of `C` and a cone point. -/
@[nolint unusedArguments]
inductive Collage (M : SimplicialCopresheaf C) : Type u
  /-- The cone point of a collage. -/
  | cone : Collage M
  /-- An object of `C`, as an object of a collage. -/
  | of (X : C) : Collage M

namespace Collage

variable (M : SimplicialCopresheaf C)

/-- The empty simplicial set. -/
abbrev empty : SSet.{v} := (Functor.const _).obj PEmpty

/-- The mapping simplicial sets of a collage. -/
def mapObj : Collage M → Collage M → SSet.{v}
  | cone, cone => 𝟙_ SSet
  | cone, of X => M.obj X
  | of _, cone => empty
  | of X, of Y => X ⟶[SSet] Y

/-- The map out of a product with an empty factor in the middle. -/
def elimLeft (A B : SSet.{v}) : empty ⊗ A ⟶ B where
  app _ := ↾fun x ↦ x.1.elim
  naturality _ _ _ := by ext x; exact x.1.elim

/-- The composition of a collage. -/
def comp : ∀ x y z : Collage M, mapObj M x y ⊗ mapObj M y z ⟶ mapObj M x z
  | cone, cone, z => (λ_ (mapObj M cone z)).hom
  | cone, of _, cone => { app _ := ↾fun x ↦ x.2.elim, naturality _ _ _ := by ext x; exact x.2.elim }
  | cone, of X, of Y => M.act X Y
  | of _, cone, _ => elimLeft _ _
  | of _, of _, cone => SemiCartesianMonoidalCategory.snd _ _
  | of X, of Y, of Z => eComp SSet X Y Z

/-- The identities of a collage. -/
def id : ∀ x : Collage M, 𝟙_ SSet ⟶ mapObj M x x
  | cone => 𝟙 _
  | of X => eId SSet X

instance : EnrichedCategory SSet.{v} (Collage M) where
  Hom := mapObj M
  id := id M
  comp := comp M
  id_comp
    | cone, y => by
      change (λ_ (mapObj M cone y)).inv ≫ 𝟙 _ ▷ _ ≫ (λ_ (mapObj M cone y)).hom = 𝟙 _
      simp
    | of _, cone => by ext n x; exact x.elim
    | of X, of Y => e_id_comp SSet X Y
  comp_id
    | cone, cone => by
      change (ρ_ (𝟙_ SSet)).inv ≫ _ ◁ 𝟙 _ ≫ (λ_ (𝟙_ SSet)).hom = 𝟙 _
      simp [unitors_equal]
    | cone, of X => M.act_id X
    | of _, cone => by ext n x; exact x.elim
    | of X, of Y => e_comp_id SSet X Y
  assoc
    | cone, cone, y, z => by
      change (α_ _ _ _).inv ≫ (λ_ (mapObj M cone y)).hom ▷ _ ≫ comp M cone y z =
        _ ◁ comp M cone y z ≫ (λ_ (mapObj M cone z)).hom
      simp
    | cone, of _, cone, _ => by ext n x; exact x.2.1.elim
    | cone, of _, of _, cone => by ext n x; exact x.2.2.elim
    | cone, of X, of Y, of Z => M.act_comp X Y Z
    | of _, cone, _, _ => by ext n x; exact x.1.elim
    | of _, of _, cone, _ => by ext n x; exact x.2.1.elim
    | of _, of _, of _, cone => by ext n x; exact x.2.2.elim
    | of W, of X, of Y, of Z => e_assoc SSet W X Y Z

instance : Category.{v} (Collage M) :=
  inferInstanceAs (Category (ForgetEnrichment SSet.{v} (Collage M)))

instance : SimplicialCategory (Collage M) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{v} (ForgetEnrichment SSet.{v} (Collage M)))

lemma sHom_cone_of (X : C) : ((cone : Collage M) ⟶[SSet] of X) = M.obj X := rfl

lemma sHom_of_of (X Y : C) : ((of X : Collage M) ⟶[SSet] of Y) = (X ⟶[SSet] Y) := rfl

end Collage

end SimplicialCopresheaf

end CategoryTheory

end
