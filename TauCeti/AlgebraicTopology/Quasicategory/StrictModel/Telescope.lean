/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialNerve.TelescopeFunctor
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Product
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Single

/-!
# Marked telescopes

Let `C` be a simplicial category with a simplicial functor `U` to simplicial sets, and suppose that
each `U Y` is equipped with marked maps out of some shapes `T i`, which are preserved by the
morphisms of `C`. We equip the telescope of a homotopy coherent diagram in `C` with the largest
family of marked maps for which every coherent cocone sends marked maps to marked maps.

If one of the shapes is an interval, and the edges of the mapping simplicial sets of `C` act by
marked edges, then the object at the last vertex is a deformation retract of the telescope, as a
simplicial set with marked maps.

## Main definitions

* `SSet.Marking U T`: marked maps out of the shapes `T i` that are preserved by the
  morphisms of `C`.
* `SSet.Marking.functor`: the functor from `C` to simplicial sets with marked maps.
* `SSet.ShapeMarked.cylinder`: the product of a simplicial set with marked maps and an interval.
* `SSet.Marking.telescope`: the telescope of a diagram with its marked maps, with the functoriality
  `SSet.Marking.telescopeMap`, the inclusion `SSet.Marking.incl`, the retraction
  `SSet.Marking.retraction` and the homotopy `SSet.Marking.homotopy`.

## References

* J. Lurie, *Higher Topos Theory*, §§3.1.1 and A.3.
-/

public section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory

universe v u w

namespace SSet

variable {ι : Type v} {T : ι → SSet.{w}}

namespace ShapeMarked

variable {i₀ : ι} (e₀ : T i₀ ≅ Δ[1])

/-- The product with an interval whose edge is marked. -/
@[expose]
def cylinder (A : ShapeMarked T) : ShapeMarked T := prod A (single e₀.hom)

/-- The inclusion of one end of the cylinder. -/
@[expose]
def cylinderι (A : ShapeMarked T) (v : Δ[1] _⦋0⦌) : A ⟶ cylinder e₀ A :=
  homMk (lift (𝟙 _) (const v)) (fun _ m ↦ .inl (m, v)) fun _ m ↦ by
    refine (CartesianMonoidalCategory.comp_lift _ _ _).trans ?_
    exact congrArg₂ lift (Category.comp_id _) (comp_const _ _)

@[simp]
lemma cylinderι_right (A : ShapeMarked T) (v : Δ[1] _⦋0⦌) :
    (cylinderι e₀ A v).right = lift (𝟙 _) (const v) := (rfl)

lemma marked_cylinder_inl (A : ShapeMarked T) {i : ι} (m : A.Label i) (v : Δ[1] _⦋0⦌) :
    (cylinder e₀ A).marked (i := i) (.inl (m, v)) = A.marked m ≫ lift (𝟙 _) (const v) :=
  ((CartesianMonoidalCategory.comp_lift _ _ _).trans
    (congrArg₂ lift (Category.comp_id _) (comp_const _ _))).symm

lemma marked_cylinder_inr (A : ShapeMarked T) (x : A.right _⦋0⦌) :
    (cylinder e₀ A).marked (i := i₀) (.inr (x, singleLabel e₀.hom)) =
      e₀.hom ≫ lift (const x) (𝟙 _) :=
  (congrArg (lift (const x)) (marked_singleLabel e₀.hom)).trans
    ((CartesianMonoidalCategory.comp_lift _ _ _).trans
      (congrArg₂ lift (comp_const _ _) (Category.comp_id _))).symm

end ShapeMarked

variable {C : Type u} [Category.{w} C] [SimplicialCategory C]

/-- Marked maps out of the shapes `T i` to the simplicial sets `U Y` that are preserved by the
morphisms of `C`. -/
structure Marking (U : EnrichedFunctor SSet C SSet.{w}) (T : ι → SSet.{w}) where
  /-- The marked maps. -/
  IsMarked {i : ι} {Y : C} (φ : T i ⟶ U.obj Y) : Prop
  isMarked_comp {i : ι} {Y Y' : C} {φ : T i ⟶ U.obj Y} (hφ : IsMarked φ) (f : Y ⟶ Y') :
    IsMarked (φ ≫ (underlyingFunctor U).map f)

namespace Marking

variable {U : EnrichedFunctor SSet C SSet.{w}} (𝓜 : Marking U T)

/-- The functor from `C` to simplicial sets with marked maps. -/
@[expose]
def functor : C ⥤ ShapeMarked T where
  obj Y := .mk (U.obj Y) (fun i ↦ {φ : T i ⟶ U.obj Y // 𝓜.IsMarked φ}) fun _ φ ↦ φ.val
  map f := ShapeMarked.homMk ((underlyingFunctor U).map f)
    (fun _ φ ↦ ⟨_, 𝓜.isMarked_comp φ.property f⟩) fun _ _ ↦ rfl
  map_id Y := ShapeMarked.hom_ext ((underlyingFunctor U).map_id Y) fun _ φ ↦ Subtype.ext (by
    exact (congrArg (φ.val ≫ ·) ((underlyingFunctor U).map_id Y)).trans (Category.comp_id _))
  map_comp f g := ShapeMarked.hom_ext ((underlyingFunctor U).map_comp f g) fun _ φ ↦
    Subtype.ext (by
      exact (congrArg (φ.val ≫ ·) ((underlyingFunctor U).map_comp f g)).trans
        (Category.assoc _ _ _).symm)

variable {i₀ : ι} (e₀ : T i₀ ≅ Δ[1])

/-- The edges of the mapping simplicial sets of `C` act on vertices by marked edges. -/
@[expose]
def EdgesMarked : Prop :=
  ∀ ⦃X Y : C⦄ (h : (sHom X Y) _⦋1⦌) (x : U.obj X _⦋0⦌),
    𝓜.IsMarked (e₀.hom ≫ yonedaEquiv.symm
      (sHomEval ((U.map X Y).app _ h) ((U.obj X).σ 0 x)))

variable {J J' : Type w} [LinearOrder J] [LinearOrder J']

/-- The homotopy coherent diagram of simplicial sets of a homotopy coherent diagram in `C`. -/
abbrev action (U : EnrichedFunctor SSet C SSet.{w})
    (F : EnrichedFunctor SSet (SimplicialThickening J) C) : CoherentAction J :=
  .ofFunctor (F.comp SSet U)

section cocone

variable (F : EnrichedFunctor SSet (SimplicialThickening J) C)

/-- A map out of the telescope is a marked cocone if its restrictions to the objects of the diagram
preserve marked maps and if it sends the edges in the direction of the rays to marked edges. -/
structure IsMarkedCocone {Y : C} (g : (action U F).telescope ⟶ U.obj Y) : Prop where
  slice {i : J} (r : RayChain i ⦋0⦌) {l : ι} {φ : T l ⟶ U.obj (F.obj ⟨i⟩)}
    (hφ : 𝓜.IsMarked φ) : 𝓜.IsMarked (φ ≫ (action U F).slice r ≫ g)
  edge {i : J} (x : U.obj (F.obj ⟨i⟩) _⦋0⦌) (r : RayChain i ⦋1⦌) :
    𝓜.IsMarked (e₀.hom ≫ yonedaEquiv.symm (g.app _
      ((action U F).simplexMk ((U.obj (F.obj ⟨i⟩)).σ 0 x) r)))

/-- The telescope with its marked maps. -/
@[expose]
def telescope : ShapeMarked T :=
  .mk (action U F).telescope
    (fun l ↦ {φ : T l ⟶ (action U F).telescope // ∀ ⦃Y : C⦄ (g : _ ⟶ U.obj Y),
      𝓜.IsMarkedCocone e₀ F g → 𝓜.IsMarked (φ ≫ g)}) fun _ φ ↦ φ.val

variable {𝓜 F}

/-- Maps from the telescope to the simplicial set of an object of `C` given by marked cocones. -/
@[expose]
def desc {Y : C} (g : (action U F).telescope ⟶ U.obj Y) (hg : 𝓜.IsMarkedCocone e₀ F g) :
    𝓜.telescope e₀ F ⟶ 𝓜.functor.obj Y :=
  ShapeMarked.homMk g (fun _ φ ↦ ⟨φ.val ≫ g, φ.property g hg⟩) fun _ _ ↦ rfl

variable (𝓜 F)

/-- The map from an object of the diagram to the telescope given by a ray. -/
@[expose]
def slice {i : J} (r : RayChain i ⦋0⦌) : 𝓜.functor.obj (F.obj ⟨i⟩) ⟶ 𝓜.telescope e₀ F :=
  ShapeMarked.homMk ((action U F).slice r)
    (fun _ φ ↦ ⟨φ.val ≫ (action U F).slice r, fun _ _ hg ↦ hg.slice r φ.property⟩) fun _ _ ↦ rfl

/-- The functoriality of the telescope in the linear order. -/
@[expose]
def telescopeMap (θ : J' →o J) :
    𝓜.telescope e₀ ((SimplicialThickening.functor θ).comp SSet F) ⟶ 𝓜.telescope e₀ F :=
  ShapeMarked.homMk ((action U F).telescopeMap θ)
    (fun _ φ ↦ ⟨φ.val ≫ (action U F).telescopeMap θ, fun _ _ hg ↦
      (congrArg 𝓜.IsMarked (Category.assoc _ _ _)).mpr
        (φ.property _ ⟨fun r _ _ hφ ↦ hg.slice (r.image θ) hφ,
          fun x r ↦ hg.edge x (r.image θ)⟩)⟩) fun _ _ ↦ rfl

section top

variable {k : J} (hk : IsTop k)

/-- The inclusion of the last object of the diagram into the telescope. -/
@[expose]
def incl (k : J) : 𝓜.functor.obj (F.obj ⟨k⟩) ⟶ 𝓜.telescope e₀ F :=
  𝓜.slice e₀ F (.refl k _)

variable {𝓜 e₀}

lemma isMarkedCocone_retraction (h𝓜 : 𝓜.EdgesMarked e₀) :
    𝓜.IsMarkedCocone (Y := F.obj ⟨k⟩) e₀ F ((action U F).retraction hk) where
  slice {i} r l φ hφ := by
    obtain ⟨f, hf⟩ := exists_eHomEquiv_eq F (r.toPath hk)
    refine (congrArg (fun a ↦ 𝓜.IsMarked (φ ≫ a)) ?_).mpr (𝓜.isMarked_comp hφ f)
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext (C := Type w) _ _ fun x ↦ ?_)
    refine .trans ?_ (underlyingFunctor_map_app U f x).symm
    exact congrArg (fun a ↦ sHomEval ((U.map _ _).app n a) x) (hf n.unop).symm
  edge {i} x r := h𝓜 ((F.map ⟨i⟩ ⟨k⟩).app _ (r.toPath hk).toNerve) x

/-- The retraction of the telescope to the last object of the diagram. -/
@[expose]
def retraction (h𝓜 : 𝓜.EdgesMarked e₀) : 𝓜.telescope e₀ F ⟶ 𝓜.functor.obj (F.obj ⟨k⟩) :=
  desc e₀ _ (isMarkedCocone_retraction F hk h𝓜)

@[reassoc]
lemma incl_retraction (h𝓜 : 𝓜.EdgesMarked e₀) :
    𝓜.incl e₀ F k ≫ retraction F hk h𝓜 = 𝟙 _ :=
  ShapeMarked.hom_ext ((action U F).incl_retraction hk) fun _ φ ↦ Subtype.ext (by
    exact (Category.assoc _ _ _).trans ((congrArg (φ.val ≫ ·)
      ((action U F).incl_retraction hk)).trans (Category.comp_id _)))

/-- The homotopy between the identity of the telescope and the retraction to the last object. -/
@[expose]
def homotopy (h𝓜 : 𝓜.EdgesMarked e₀) :
    ShapeMarked.cylinder e₀ (𝓜.telescope e₀ F) ⟶ 𝓜.telescope e₀ F :=
  ShapeMarked.homMk ((action U F).homotopy hk)
    (fun _ m ↦ ⟨(ShapeMarked.cylinder e₀ (𝓜.telescope e₀ F)).marked m ≫ (action U F).homotopy hk,
      fun Y g hg ↦ by
      refine (congrArg 𝓜.IsMarked (Category.assoc _ _ _)).mpr ?_
      obtain ⟨φ, v⟩ | ⟨x, ⟨⟨rfl⟩⟩⟩ := m
      · have h₀ := ShapeMarked.marked_cylinder_inl e₀ (𝓜.telescope e₀ F) φ v
        obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        fin_cases v
        · refine (congrArg 𝓜.IsMarked ?_).mpr (φ.property g hg)
          refine (congrArg (· ≫ _) h₀).trans ((Category.assoc _ _ _).trans
            (congrArg (φ.val ≫ ·) ?_))
          exact (action U F).ι₀_homotopy_assoc hk g
        · refine (congrArg 𝓜.IsMarked ?_).mpr (hg.slice (.refl k _)
            (φ.property _ (isMarkedCocone_retraction F hk h𝓜)))
          refine (congrArg (· ≫ _) h₀).trans ((Category.assoc _ _ _).trans
            (.trans (congrArg (φ.val ≫ ·) ?_) (Category.assoc _ _ _).symm))
          exact (action U F).ι₁_homotopy_assoc hk g
      · obtain ⟨i, x, r, rfl⟩ := (action U F).simplexMk_surjective x
        refine (congrArg 𝓜.IsMarked ?_).mpr (hg.edge x
          ((r.restrict (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).addTop hk OrderHom.id))
        refine (congrArg (· ≫ _) (ShapeMarked.marked_cylinder_inr e₀ (𝓜.telescope e₀ F) _)).trans
          ((Category.assoc _ _ _).trans (congrArg (e₀.hom ≫ ·) ?_))
        refine (Equiv.eq_symm_apply _).2 ?_
        exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ g.app _ ((action U F).simplexMk
          ((U.obj (F.obj ⟨i⟩)).map f.op x)
            ((r.restrict (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).addTop hk OrderHom.id)))
          (SimplexCategory.isTerminalZero.hom_ext _ _)⟩) fun _ _ ↦ rfl

@[reassoc]
lemma cylinderι_zero_homotopy (h𝓜 : 𝓜.EdgesMarked e₀) :
    ShapeMarked.cylinderι e₀ _ (stdSimplex.obj₀Equiv.symm 0) ≫ homotopy F hk h𝓜 = 𝟙 _ :=
  ShapeMarked.hom_ext ((action U F).ι₀_homotopy hk) fun _ φ ↦ Subtype.ext (by
    refine (congrArg (· ≫ _) (ShapeMarked.marked_cylinder_inl e₀ _ φ _)).trans
      ((Category.assoc _ _ _).trans (.trans (congrArg (φ.val ≫ ·) ?_) (Category.comp_id _)))
    exact (action U F).ι₀_homotopy hk)

@[reassoc]
lemma cylinderι_one_homotopy (h𝓜 : 𝓜.EdgesMarked e₀) :
    ShapeMarked.cylinderι e₀ _ (stdSimplex.obj₀Equiv.symm 1) ≫ homotopy F hk h𝓜 =
      retraction F hk h𝓜 ≫ 𝓜.incl e₀ F k :=
  ShapeMarked.hom_ext ((action U F).ι₁_homotopy hk) fun _ φ ↦ Subtype.ext (by
    refine (congrArg (· ≫ _) (ShapeMarked.marked_cylinder_inl e₀ _ φ _)).trans
      ((Category.assoc _ _ _).trans (.trans (congrArg (φ.val ≫ ·) ?_) (Category.assoc _ _ _).symm))
    exact (action U F).ι₁_homotopy hk)

end top

end cocone

end Marking

end SSet
