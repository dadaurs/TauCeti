/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.SimplicialThickening
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# The projection of a simplicial nerve to the nerve of a category

Let `C` be a simplicial category and `π : C ⥤ B` a functor from its underlying category to a category
`B`. Suppose that `π` is locally constant: morphisms of `C` which are joined by an edge of a mapping
simplicial set have the same image in `B`. Then `π` induces a map from the simplicial nerve of `C` to
the nerve of `B`.

## Main definitions

* `CategoryTheory.SimplicialNerve.IsLocallyConstant π`.
* `CategoryTheory.SimplicialNerve.projection π`: the map of simplicial nerves.
* `CategoryTheory.SimplicialNerve.sHomOver π β`: the morphisms of `C` over a morphism `β` of `B`, as a
  subcomplex of the mapping simplicial set.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5 and Proposition 2.4.1.10.
-/

public section

open CategoryTheory EnrichedCategory SimplicialCategory Opposite Simplicial SSet

universe v u u' v'

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A functor from a simplicial category to a category is locally constant if morphisms which are
joined by an edge have the same image. -/
class IsLocallyConstant {B : Type u'} [Category.{v'} B] (π : C ⥤ B) : Prop where
  map_eq {X Y : C} (s : (sHom X Y) _⦋1⦌) :
    π.map ((homEquiv' X Y).symm ((sHom X Y).δ 1 s)) =
      π.map ((homEquiv' X Y).symm ((sHom X Y).δ 0 s))

section

variable {B : Type u'} [Category.{v'} B] (π : C ⥤ B)

/-- The morphisms over a morphism `β` of `B`, as a subcomplex of the mapping simplicial set. -/
def sHomOver {X Y : C} (β : π.obj X ⟶ π.obj Y) : (sHom X Y).Subcomplex :=
  fullEnhancedSubcategory _ fun x ↦ π.map ((homEquiv' X Y).symm x) = β

lemma range_le_sHomOver_iff {X Y : C} {β : π.obj X ⟶ π.obj Y} {T : SSet.{v}} (t : T ⟶ sHom X Y) :
    Subcomplex.range t ≤ sHomOver π β ↔
      ∀ x : T _⦋0⦌, π.map ((homEquiv' X Y).symm (t.app _ x)) = β :=
  range_le_fullEnhancedSubcategory_iff _ _

variable [IsLocallyConstant π]

variable {π} in
lemma IsLocallyConstant.map_eq_of_edge {X Y : C} {x y : (sHom X Y) _⦋0⦌}
    (e : (sHom X Y).Edge x y) :
    π.map ((homEquiv' X Y).symm x) = π.map ((homEquiv' X Y).symm y) := by
  have h := IsLocallyConstant.map_eq (π := π) e.edge
  rwa [e.src_eq, e.tgt_eq] at h

open SimplicialThickening

variable {J : Type v} [LinearOrder J]

omit [IsLocallyConstant π] in
/-- The vertex given by the values of the functor `toFunctor G`. -/
lemma homEquiv'_toFunctor_map (G : EnrichedFunctor SSet (SimplicialThickening J) C)
    {i j : SimplicialThickening J} (h : i.as ⟶ j.as) :
    homEquiv' _ _ ((toFunctor G).map h) =
      (G.map i j).app (op ⦋0⦌) (nerveEquiv.symm (Path.Icc (leOfHom h))) := by
  rw [homEquiv', Equiv.trans_apply, eHomEquiv_toFunctor_map, SSet.unitHomEquiv_comp]
  exact congrArg ((G.map i j).app _) (unitHomEquiv_pathVertex (leOfHom h))

/-- The image in `B` of the morphism given by a path does not depend on the path. -/
lemma map_app_path (G : EnrichedFunctor SSet (SimplicialThickening J) C)
    {i j : SimplicialThickening J} (p : (i ⟶[SSet] j) _⦋0⦌) (h : i.as ⟶ j.as) :
    π.map ((homEquiv' _ _).symm ((G.map i j).app _ p)) = π.map ((toFunctor G).map h) := by
  let e : (nerve (Path i.as j.as)).Edge p (nerveEquiv.symm (Path.Icc (leOfHom h))) :=
    (nerve.edgeMk (x := nerveEquiv p) (y := Path.Icc (leOfHom h)) (InducedCategory.homMk (homOfLE fun k hk ↦
        (Path.Icc_I (leOfHom h)).symm ▸
          ⟨(nerveEquiv p).left_le k hk, (nerveEquiv p).le_right k hk⟩))).ofEq
          (nerveEquiv.symm_apply_apply p) rfl
  refine (IsLocallyConstant.map_eq_of_edge (π := π) (e.map (G.map i j))).trans ?_
  exact congrArg π.map ((Equiv.symm_apply_eq _).2 (homEquiv'_toFunctor_map G h).symm)

end

section

variable {B : Type (max u v)} [SmallCategory B] (π : C ⥤ B) [IsLocallyConstant π]

open SimplicialThickening

/-- The equivalence of a finite linear order with its universe lift, as a functor. -/
private def up (n : ℕ) : Fin (n + 1) ⥤ ULift.{v} (Fin (n + 1)) :=
  Monotone.functor (f := ULift.up) fun _ _ h ↦ h

/-- The map from the simplicial nerve of `C` to the nerve of `B` given by a locally constant functor
from `C` to `B`. -/
def projection : SimplicialNerve C ⟶ nerve B where
  app n := ↾fun G ↦ up n.unop.len ⋙ toFunctor G ⋙ π
  naturality m n f := by
    ext G
    refine Functor.ext (fun i ↦ rfl) fun i j h ↦ ?_
    refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine .trans (congrArg π.map ((Equiv.eq_symm_apply _).2 (homEquiv'_toFunctor_map _ _))) ?_
    exact map_app_path π G _ _

@[simp]
lemma projection_app_obj {n : SimplexCategoryᵒᵖ} (G : (SimplicialNerve C).obj n)
    (i : Fin (n.unop.len + 1)) :
    ((projection π).app n G).obj i = π.obj (G.obj ⟨⟨i⟩⟩) :=
  (rfl)

/-- The projection to the nerve restricts to the map of nerves given by `π`. -/
lemma projection_app_fromNerve (n : SimplexCategoryᵒᵖ) (G : (nerve C).obj n) :
    (projection π).app n ((fromNerve C).app n G) = (show Fin (n.unop.len + 1) ⥤ C from G) ⋙ π := by
  change up n.unop.len ⋙ toFunctor ((fromNerve C).app n G) ⋙ π = _
  rw [fromNerve_app_apply, toFunctor_ofFunctor]
  exact Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The projection on vertices. -/
@[simp]
lemma projection_app_vertexEquiv_symm (X : C) :
    (projection π).app _ ((vertexEquiv C).symm X) = nerveEquiv.symm (π.obj X) := by
  rw [vertexEquiv_symm_apply]
  exact (projection_app_fromNerve π _ _).trans (ComposableArrows.ext₀ rfl)

/-- The projection on edges. -/
@[simp]
lemma projection_app_edgeMk_edge {X Y : C} (f : X ⟶ Y) :
    (projection π).app _ (edgeMk f).edge = (nerve.edgeMk (π.map f)).edge := by
  rw [edgeMk_edge, nerve.edgeMk_edge]
  exact (projection_app_fromNerve π _ _).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The projection of a locally Kan simplicial nerve to the nerve of a category is an inner
fibration. -/
instance innerFibration_projection [(SimplicialNerve C).Quasicategory] :
    InnerFibration (projection π) :=
  inferInstance

end

end CategoryTheory.SimplicialNerve

end
