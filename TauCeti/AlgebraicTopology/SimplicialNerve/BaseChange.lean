/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.Restriction
public import TauCeti.AlgebraicTopology.SimplicialNerve.Projection
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory

/-!
# Base change of a simplicial category along a simplex of the base

Let `C` be a simplicial category with a locally constant functor `π : C ⥤ B` to a category `B`, and
let `T : J ⥤ B` be a functor from a category `J` in which there is at most one morphism between two
objects. The *base change* of `C` along `T` has as objects the pairs of an object `j` of `J` and an
object of `C` over `T j`. Its mapping simplicial sets consist of the morphisms of `C` over the
images under `T` of the morphisms of `J`; they are unions of connected components of the mapping
simplicial sets of `C`.

A map `K ⟶ N(C)` together with a map `K ⟶ N(J)` which agree in `N(B)` gives a map from `K` to the
simplicial nerve of the base change.

## Main definitions

* `CategoryTheory.SimplicialNerve.BaseChange π T`.
* `CategoryTheory.SimplicialNerve.BaseChange.lift`: the map to the simplicial nerve.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.10.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory SimplicialCategory Opposite Simplicial SSet

universe v u u' v' w

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {B : Type u'} [Category.{v'} B] (π : C ⥤ B)
  {J : Type w} [Category.{w} J] [Quiver.IsThin J] (T : J ⥤ B)

namespace BaseChange

/-- An object of `J` and an object of `C` with the same image in `B`. -/
structure Index where
  /-- The object of `J`. -/
  idx : J
  /-- The object of `C`. -/
  obj : C
  over : π.obj obj = T.obj idx

variable {π T}

/-- The condition on a morphism of `C` to lie over the image of a morphism of `J`. -/
@[expose]
def IsOver (X Y : Index π T) (f : X.obj ⟶ Y.obj) : Prop :=
  ∃ h : X.idx ⟶ Y.idx, π.map f = eqToHom X.over ≫ T.map h ≫ eqToHom Y.over.symm

omit [SimplicialCategory C] in
lemma isOver_iff {X Y : Index π T} {f : X.obj ⟶ Y.obj} (h : X.idx ⟶ Y.idx) :
    IsOver X Y f ↔ π.map f = eqToHom X.over ≫ T.map h ≫ eqToHom Y.over.symm :=
  ⟨fun ⟨h', hf⟩ ↦ Subsingleton.elim h h' ▸ hf, fun hf ↦ ⟨h, hf⟩⟩

omit [SimplicialCategory C] [Quiver.IsThin J] in
lemma isOver_id (X : Index π T) : IsOver X X (𝟙 _) :=
  ⟨𝟙 _, by simp⟩

omit [SimplicialCategory C] [Quiver.IsThin J] in
lemma IsOver.comp {X Y Z : Index π T} {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}
    (hf : IsOver X Y f) (hg : IsOver Y Z g) : IsOver X Z (f ≫ g) := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨k, hg⟩ := hg
  exact ⟨h ≫ k, by simp [hf, hg]⟩

variable (π T) in
/-- The mapping simplicial sets of the base change. -/
@[expose]
def subcomplexes : MappingSubcomplexes (fun X : Index π T ↦ X.obj) where
  sub X Y := fullEnhancedSubcategory _ fun x ↦ IsOver X Y ((homEquiv' _ _).symm x)
  id_mem X := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 (by
    rw [Equiv.symm_apply_apply]
    exact isOver_id X)
  comp_mem {X Y Z n x y} hx hy := by
    rw [mem_fullEnhancedSubcategory_obj_iff] at hx hy ⊢
    refine fun f ↦ (congrArg (IsOver X Z) ?_).mp ((hx f).comp (hy f))
    rw [Equiv.eq_symm_apply, homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact NatTrans.naturality_apply (sHomComp X.obj Y.obj Z.obj) f.op
      (show (sHom X.obj Y.obj ⊗ sHom Y.obj Z.obj).obj n from (x, y))

end BaseChange

/-- The base change of a simplicial category over `B` along a functor `T : J ⥤ B`. -/
abbrev BaseChange := (BaseChange.subcomplexes π T).Obj

namespace BaseChange

instance [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] (X Y : BaseChange π T) :
    SSet.KanComplex (X ⟶[SSet] Y) :=
  inferInstanceAs (SSet.KanComplex (fullEnhancedSubcategory _ _ : SSet))

end BaseChange

section Lift

variable {B : Type (max u v)} [SmallCategory B] {π : C ⥤ B} [IsLocallyConstant π] {m : ℕ}
  {T : ComposableArrows B m}

open SimplicialThickening

namespace BaseChange

/-- The functor of linear orders given by a simplex of `Δ[m]`. -/
private def simplexFunctor {m : ℕ} {n : SimplexCategoryᵒᵖ} (t : (Δ[m] : SSet.{w}).obj n) :
    Fin (n.unop.len + 1) ⥤ Fin (m + 1) :=
  (stdSimplex.asOrderHom t).monotone.functor

omit [IsLocallyConstant π] in
private lemma app_yonedaEquiv_symm {B : Type w} [SmallCategory B] {T : ComposableArrows B m}
    {n : SimplexCategoryᵒᵖ} (t : (Δ[m] : SSet.{w}).obj n) :
    ((SSet.yonedaEquiv (X := nerve B)).symm T).app n t = simplexFunctor t ⋙ T :=
  rfl

/-- The object of the base change given by a vertex of a simplex over `T`. -/
private def liftIndex {n : SimplexCategoryᵒᵖ} (G : (SimplicialNerve C).obj n)
    (t : (Δ[m] : SSet.{max u v}).obj n) (h : (projection π).app n G = simplexFunctor t ⋙ T)
    (i : SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) : Index π T :=
  ⟨(simplexFunctor t).obj i.as.down, EnrichedFunctor.obj G i, Functor.congr_obj h i.as.down⟩

private lemma range_map_le {n : SimplexCategoryᵒᵖ} (G : (SimplicialNerve C).obj n)
    (t : (Δ[m] : SSet.{max u v}).obj n) (h : (projection π).app n G = simplexFunctor t ⋙ T)
    (i j : SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) :
    Subcomplex.range (EnrichedFunctor.map G i j) ≤
      (subcomplexes π T).sub (liftIndex G t h i) (liftIndex G t h j) := by
  refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun p ↦ ?_
  have hij : i.as ≤ j.as := Path.le (p.obj 0)
  refine ⟨(simplexFunctor t).map (homOfLE hij), ?_⟩
  refine (map_app_path π G p (homOfLE hij)).trans ?_
  exact Functor.congr_hom h (homOfLE hij : i.as.down ⟶ j.as.down)

/-- The simplices of the simplicial nerve of the base change. -/
private noncomputable def liftSimplex {n : SimplexCategoryᵒᵖ} (G : (SimplicialNerve C).obj n)
    (t : (Δ[m] : SSet.{max u v}).obj n) (h : (projection π).app n G = simplexFunctor t ⋙ T) :
    (SimplicialNerve (BaseChange π T)).obj n :=
  MappingSubcomplexes.lift (S := subcomplexes π T) (liftIndex G t h) (EnrichedFunctor.map G)
    (EnrichedFunctor.map_id G) (EnrichedFunctor.map_comp G) (range_map_le G t h)

private lemma liftSimplex_comp_incl {n : SimplexCategoryᵒᵖ} (G : (SimplicialNerve C).obj n)
    (t : (Δ[m] : SSet.{max u v}).obj n) (h : (projection π).app n G = simplexFunctor t ⋙ T) :
    EnrichedFunctor.comp SSet (liftSimplex G t h) (subcomplexes π T).incl = G := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun i j ↦ ?_
  exact (Category.comp_id _).trans (Subcomplex.lift_ι _ (range_map_le G t h i j))

private lemma liftSimplex_congr {n : SimplexCategoryᵒᵖ} {G G' : (SimplicialNerve C).obj n}
    {t t' : (Δ[m] : SSet.{max u v}).obj n} (hG : G = G') (ht : t = t')
    (h : (projection π).app n G = simplexFunctor t ⋙ T)
    (h' : (projection π).app n G' = simplexFunctor t' ⋙ T) :
    liftSimplex G t h = liftSimplex G' t' h' := by
  subst hG ht
  rfl

private lemma map_liftSimplex {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n')
    (G : (SimplicialNerve C).obj n) (t : (Δ[m] : SSet.{max u v}).obj n)
    (h : (projection π).app n G = simplexFunctor t ⋙ T)
    (h' : (projection π).app n' ((SimplicialNerve C).map f G) =
      simplexFunctor ((Δ[m] : SSet.{max u v}).map f t) ⋙ T) :
    (SimplicialNerve (BaseChange π T)).map f (liftSimplex G t h) =
      liftSimplex ((SimplicialNerve C).map f G) ((Δ[m] : SSet.{max u v}).map f t) h' :=
  rfl

variable {K : SSet.{max u v}}

/-- A map from `K` to the simplicial nerve of `C` over an `m`-simplex `T` of the nerve of `B` gives
a map to the simplicial nerve of the base change of `C` along `T`. -/
noncomputable def lift (σ : K ⟶ SimplicialNerve C) (t : K ⟶ Δ[m])
    (h : σ ≫ projection π = t ≫ (SSet.yonedaEquiv (X := nerve B)).symm T) :
    K ⟶ SimplicialNerve (BaseChange π T) where
  app n := ↾fun x ↦ liftSimplex (σ.app n x) (t.app n x)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h n) x).trans (app_yonedaEquiv_symm _))
  naturality n n' f := by
    ext x
    have h₁ : σ.app n' (K.map f x) = (SimplicialNerve C).map f (σ.app n x) :=
      NatTrans.naturality_apply σ f x
    have h₂ : t.app n' (K.map f x) = (Δ[m] : SSet.{max u v}).map f (t.app n x) :=
      NatTrans.naturality_apply t f x
    have h₃ {k : SimplexCategoryᵒᵖ} (y : K.obj k) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app h k) y).trans
      (app_yonedaEquiv_symm _)
    exact (liftSimplex_congr h₁ h₂ (h₃ _) (h₁ ▸ h₂ ▸ h₃ _)).trans (map_liftSimplex f _ _ (h₃ x)
    _).symm

lemma lift_simplicialNerveMap_incl (σ : K ⟶ SimplicialNerve C) (t : K ⟶ Δ[m])
    (h : σ ≫ projection π = t ≫ (SSet.yonedaEquiv (X := nerve B)).symm T) :
    lift σ t h ≫ simplicialNerveMap (subcomplexes π T).incl = σ := by
  ext n x
  exact (simplicialNerveMap_app (subcomplexes π T).incl n _).trans (liftSimplex_comp_incl _ _ _)

/-- The index of the vertices in the image of `lift σ t h` is given by `t`. -/
lemma idx_vertexEquiv_lift_app (σ : K ⟶ SimplicialNerve C) (t : K ⟶ Δ[m])
    (h : σ ≫ projection π = t ≫ (SSet.yonedaEquiv (X := nerve B)).symm T) (x : K _⦋0⦌) :
    (vertexEquiv _ ((lift σ t h).app _ x)).idx.idx = stdSimplex.asOrderHom (t.app _ x) 0 :=
  congrArg (fun X : BaseChange π T ↦ X.idx.idx) (vertexEquiv_apply _ ((lift σ t h).app _ x))

omit [SimplicialCategory C] [IsLocallyConstant π] in
private lemma map_eq_of_eq {J : Type*} [Category* J] [Quiver.IsThin J] {B : Type*} [Category* B]
    (T : J ⥤ B) {a b i j : J} (ha : a = i) (hb : b = j) (f : a ⟶ b) (h : i ⟶ j) :
    T.map f = eqToHom (congrArg T.obj ha) ≫ T.map h ≫ eqToHom (congrArg T.obj hb.symm) := by
  subst ha hb
  simp [Subsingleton.elim f h]

/-- An `m`-simplex of the simplicial nerve of the base change along `T` lies over `T` if its `i`-th
vertex has index `i`. -/
lemma projection_app_simplicialNerveMap_incl (G : (SimplicialNerve (BaseChange π T)) _⦋m⦌)
    (hG : ∀ i : Fin (m + 1), (EnrichedFunctor.obj G ⟨⟨i⟩⟩).idx.idx = i) :
    (projection π).app _ ((simplicialNerveMap (subcomplexes π T).incl).app _ G) = T := by
  rw [simplicialNerveMap_app]
  have h₀ (i : Fin (m + 1)) : π.obj (EnrichedFunctor.obj G ⟨⟨i⟩⟩).idx.obj = T.obj i :=
    (EnrichedFunctor.obj G ⟨⟨i⟩⟩).idx.over.trans (congrArg T.obj (hG i))
  refine Functor.ext h₀ fun i j h ↦ ?_
  have h' : i ≤ j := leOfHom h
  have hij : (ULift.up.{v} i) ⟶ (ULift.up.{v} j) := homOfLE h'
  have key := homEquiv'_toFunctor_map (EnrichedFunctor.comp SSet G (subcomplexes π T).incl)
    (i := ⟨⟨i⟩⟩) (j := ⟨⟨j⟩⟩) hij
  obtain ⟨f, hf⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
    ((EnrichedFunctor.map G ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌)
      ((nerveEquiv (C := Path (ULift.up.{v} i) (ULift.up.{v} j))).symm
        (Path.Icc (leOfHom hij)))).property
  refine (congrArg π.map ((Equiv.eq_symm_apply _).2 key)).trans (hf.trans ?_)
  rw [map_eq_of_eq T (hG i) (hG j) f h]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

end BaseChange

end Lift

end CategoryTheory.SimplicialNerve

end
