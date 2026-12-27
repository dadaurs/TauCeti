/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete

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
* `CategoryTheory.SimplicialCopresheaf.WithCone C`: the type `C` with a cone point added.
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

/-- The type `C` with a cone point added. -/
inductive WithCone (C : Type u) : Type u
  /-- The cone point. -/
  | cone : WithCone C
  /-- An element of `C`. -/
  | of (X : C) : WithCone C

/-- The objects of the collage of a simplicial copresheaf: the objects of `C` and a cone point.
They do not depend on the copresheaf, so that morphisms of copresheaves induce functors of collages
that are the identity on objects. -/
@[nolint unusedArguments]
def Collage (_ : SimplicialCopresheaf C) : Type u := WithCone C

open WithCone

namespace Collage

variable (M : SimplicialCopresheaf C)

/-- The empty simplicial set. -/
abbrev empty : SSet.{v} := (Functor.const _).obj PEmpty

/-- The mapping simplicial sets of a collage. -/
def mapObj : WithCone C → WithCone C → SSet.{v}
  | cone, cone => 𝟙_ SSet
  | cone, of X => M.obj X
  | of _, cone => empty
  | of X, of Y => X ⟶[SSet] Y

/-- The map out of a product with an empty factor in the middle. -/
def elimLeft (A B : SSet.{v}) : empty ⊗ A ⟶ B where
  app _ := ↾fun x ↦ x.1.elim
  naturality _ _ _ := by ext x; exact x.1.elim

/-- The composition of a collage. -/
def comp : ∀ x y z : WithCone C, mapObj M x y ⊗ mapObj M y z ⟶ mapObj M x z
  | cone, cone, z => (λ_ (mapObj M cone z)).hom
  | cone, of _, cone => { app _ := ↾fun x ↦ x.2.elim, naturality _ _ _ := by ext x; exact x.2.elim }
  | cone, of X, of Y => M.act X Y
  | of _, cone, _ => elimLeft _ _
  | of _, of _, cone => SemiCartesianMonoidalCategory.snd _ _
  | of X, of Y, of Z => eComp SSet X Y Z

/-- The identities of a collage. -/
def id : ∀ x : WithCone C, 𝟙_ SSet ⟶ mapObj M x x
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

/-- The cone point of a collage. -/
abbrev conePt : Collage M := cone

/-- An object of `C`, as an object of a collage. -/
abbrev incl (X : C) : Collage M := of X

lemma sHom_conePt_incl (X : C) : (conePt M ⟶[SSet] incl M X) = M.obj X := rfl

lemma sHom_incl_incl (X Y : C) : (incl M X ⟶[SSet] incl M Y) = (X ⟶[SSet] Y) := rfl

variable {M} in
/-- The mapping simplicial sets of the collage of a copresheaf of Kan complexes on a locally Kan
simplicial category are Kan complexes. -/
theorem kanComplex_sHom [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]
    (hM : ∀ X, SSet.KanComplex (M.obj X)) (x y : Collage M) : SSet.KanComplex (x ⟶[SSet] y) := by
  rcases x with _ | X <;> rcases y with _ | Y
  · exact inferInstanceAs (SSet.KanComplex ((Functor.const _).obj PUnit))
  · exact hM Y
  · exact inferInstanceAs (SSet.KanComplex ((Functor.const _).obj PEmpty))
  · exact inferInstanceAs (SSet.KanComplex (X ⟶[SSet] Y))

end Collage

/-- The inclusion of a simplicial category into the collage of a copresheaf on it. -/
def collageι (M : SimplicialCopresheaf C) : EnrichedFunctor SSet.{v} C (Collage M) where
  obj := Collage.incl M
  map X Y := 𝟙 (X ⟶[SSet] Y)
  map_id X := Category.comp_id _
  map_comp X Y Z := by
    ext n x
    rfl

namespace Hom

variable {M N : SimplicialCopresheaf C}

open WithCone in
/-- The maps of mapping simplicial sets of the collages given by a morphism of copresheaves. -/
def mapHom (φ : Hom M N) : ∀ x y : WithCone C, Collage.mapObj M x y ⟶ Collage.mapObj N x y
  | cone, cone => 𝟙 (𝟙_ SSet)
  | cone, of X => φ.app X
  | of _, cone => 𝟙 Collage.empty
  | of X, of Y => 𝟙 (X ⟶[SSet] Y)

open WithCone in
/-- The simplicial functor between collages given by a morphism of copresheaves. It is the identity
on objects. -/
def collageMap (φ : Hom M N) : EnrichedFunctor SSet.{v} (Collage M) (Collage N) where
  obj x := x
  map := φ.mapHom
  map_id
    | cone => Category.comp_id _
    | of _ => Category.comp_id _
  map_comp
    | cone, cone, cone => by ext n x; rfl
    | cone, cone, of X => by ext n x; rfl
    | cone, of _, cone => by ext n x; exact x.2.elim
    | cone, of X, of Y => by
      refine (φ.naturality X Y).trans ?_
      rw [← tensorHom_id]
      rfl
    | of _, cone, _ => by ext n x; exact x.1.elim
    | of _, of _, cone => by ext n x; exact x.2.elim
    | of X, of Y, of Z => by ext n x; rfl

@[simp]
lemma collageMap_obj (φ : Hom M N) (x : Collage M) : φ.collageMap.obj x = x := rfl

/-- The inclusions of `C` into the collages are compatible with the functors of collages. -/
lemma collageι_comp_collageMap (φ : Hom M N) :
    M.collageι.comp SSet φ.collageMap = N.collageι := rfl

/-- A property of maps of simplicial sets containing the identities holds for the maps of mapping
simplicial sets of `φ.collageMap` if it holds for the components of `φ`. -/
theorem mem_collageMap_map (W : MorphismProperty SSet.{v}) [W.ContainsIdentities] {φ : Hom M N}
    (h : ∀ X, W (φ.app X)) (x y : Collage M) : W (φ.collageMap.map x y) := by
  rcases x with _ | X <;> rcases y with _ | Y
  · exact W.id_mem _
  · exact h Y
  · exact W.id_mem _
  · exact W.id_mem _

end Hom

private lemma leftUnitor_hom_comp {X Y : C} (K : SSet.{v}) (f : K ⟶ (X ⟶[SSet] Y)) :
    (λ_ K).hom ≫ f = (eId SSet X ⊗ₘ f) ≫ eComp SSet X X Y := by
  rw [← cancel_epi (λ_ K).inv, Iso.inv_hom_id_assoc, tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

open Collage WithCone in
/-- The simplicial functor from the collage of `Hom(X, -)` to `C` that is the identity on `C` and
sends the cone point to `X`. -/
def collageDesc (X : C) : EnrichedFunctor SSet.{v} (Collage (corepresentable X)) C where
  obj
    | cone => X
    | of Y => Y
  map
    | cone, cone => eId SSet X
    | cone, of Y => 𝟙 (X ⟶[SSet] Y)
    | of Y, cone => { app _ := ↾fun x ↦ x.elim, naturality _ _ _ := by ext x; exact x.elim }
    | of Y, of Z => 𝟙 (Y ⟶[SSet] Z)
  map_id
    | cone => Category.id_comp _
    | of _ => Category.comp_id _
  map_comp
    | cone, cone, cone => by exact leftUnitor_hom_comp _ _
    | cone, cone, of Y => by exact leftUnitor_hom_comp _ _
    | cone, of _, cone => by ext n x; exact x.2.elim
    | cone, of Y, of Z => by ext n x; rfl
    | of _, cone, _ => by ext n x; exact x.1.elim
    | of _, of _, cone => by ext n x; exact x.2.elim
    | of X, of Y, of Z => by ext n x; rfl

end SimplicialCopresheaf

end CategoryTheory

end
