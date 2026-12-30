/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.WithTerminal.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.NerveDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SimplexCone

/-!
# Maps from the nerve of a category with an initial object adjoined

A map `r` from the nerve of the category `L` with an initial object adjoined to a simplicial set `K`
which sends the initial object to `c` gives a map from the nerve of `L` to the undercategory of `K`
at `c`. We compare the cones over the simplices of the undercategory with the cones over the
simplices of the nerve of `L`.

## Main definitions

* `SSet.adjoinStar L`: a string of arrows of `L`, preceded by the initial object.
* `SSet.cosliceLift r hr`: the map from the nerve of `L` to the undercategory.
* `SSet.SimplexIndex.coneIndex L`: the simplices of the nerve of `L`, preceded by the initial
  object.

## Main results

* `SSet.SimplexIndex.map_cosliceLift_comp_cone`

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace SSet

/-- The totally ordered set `Fin m` with an initial object adjoined is a preorder. -/
instance isThin_withInitial {m : ℕ} : Quiver.IsThin (WithInitial (Fin m)) :=
  fun i j ↦ match i, j with
  | .of i, .of j => ⟨fun f g ↦ Subsingleton.elim (α := i ⟶ j) (WithInitial.down f)
      (WithInitial.down g)⟩
  | .star, _ => ⟨fun _ _ ↦ WithInitial.starInitial.hom_ext _ _⟩
  | .of _, .star => ⟨fun f ↦ (f : PEmpty).elim⟩

/-- The string `0 < ⋯ < n`, preceded by an initial object. -/
@[expose]
def startAt (n : SimplexCategory) :
    Fin ((vertexJoin.obj n).len + 1) ⥤ WithInitial (Fin (n.len + 1)) where
  obj i := Fin.cases (motive := fun _ : Fin (n.len + 1 + 1) ↦ WithInitial (Fin (n.len + 1)))
    .star (fun i ↦ .of i) i
  map {i j} f := by
    refine Fin.cases (motive := fun i : Fin (n.len + 1 + 1) ↦ (i ≤ j) →
      (Fin.cases (motive := fun _ : Fin (n.len + 1 + 1) ↦ WithInitial (Fin (n.len + 1)))
        .star (fun i ↦ .of i) i ⟶ Fin.cases (motive := fun _ : Fin (n.len + 1 + 1) ↦
          WithInitial (Fin (n.len + 1))) .star (fun i ↦ .of i) j)) (fun _ ↦
            WithInitial.starInitial.to _) (fun i ↦ ?_) i f.le
    refine Fin.cases (motive := fun j : Fin (n.len + 1 + 1) ↦ (i.succ ≤ j) →
      (.of i ⟶ Fin.cases (motive := fun _ : Fin (n.len + 1 + 1) ↦
          WithInitial (Fin (n.len + 1))) .star (fun i ↦ .of i) j)) (fun h ↦ ?_)
            (fun j h ↦ WithInitial.incl.map (homOfLE (Fin.succ_le_succ_iff.1 h))) j
    exact (not_lt_of_ge h (Fin.succ_pos i)).elim
  map_id _ := (isThin_withInitial _ _).elim _ _
  map_comp _ _ := (isThin_withInitial _ _).elim _ _

/-- Restriction of strings preceded by an initial object. -/
lemma startAt_comp_map {m n : SimplexCategory} (φ : m ⟶ n) :
    startAt m ⋙ WithInitial.map φ.toOrderHom.monotone.functor =
      (vertexJoin.map φ).toOrderHom.monotone.functor ⋙ startAt n := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  change Fin (m.len + 1 + 1) at i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact (congrArg (startAt n).obj (vertexJoin_map_zero φ)).symm
  · exact (congrArg (startAt n).obj (vertexJoin_map_succ φ i)).symm

lemma withInitial_map_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B)
    (G : B ⥤ C) : WithInitial.map (F ⋙ G) = WithInitial.map F ⋙ WithInitial.map G := by
  refine CategoryTheory.Functor.ext (fun i ↦ by cases i <;> rfl) fun i j f ↦ ?_
  match i, j, f with
  | .of _, .of _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .star, .of _, _ => exact WithInitial.starInitial.hom_ext _ _
  | .star, .star, _ => exact WithInitial.starInitial.hom_ext _ _
  | .of _, .star, f => exact (f : PEmpty).elim

variable (L : Type u) [SmallCategory L]

variable {L} in
/-- The maps of a string preceded by the initial object. -/
lemma startAt_comp_map_map {n : SimplexCategory} (s : Fin (n.len + 1) ⥤ L)
    {i j : Fin (n.len + 1)} (h : i ≤ j) :
    (startAt n ⋙ WithInitial.map s).map (homOfLE (Fin.succ_le_succ_iff.2 h) :
      (show Fin ((vertexJoin.obj n).len + 1) from i.succ) ⟶ j.succ) =
        WithInitial.incl.map (s.map (homOfLE h)) := by
  have h' : (startAt n).map (homOfLE (Fin.succ_le_succ_iff.2 h) :
      (show Fin ((vertexJoin.obj n).len + 1) from i.succ) ⟶ j.succ) =
        WithInitial.incl.map (homOfLE h) := (isThin_withInitial _ _).elim _ _
  exact congrArg (WithInitial.map s).map h'

/-- The initial object, as a vertex of the nerve. -/
@[expose]
def starVertex : (nerve (WithInitial L)) _⦋0⦌ := nerveEquiv.symm .star

/-- A string of arrows of `L`, preceded by the initial object. -/
@[expose]
def adjoinStar : nerve L ⟶ vertexJoin.op ⋙ nerve (WithInitial L) where
  app n := ↾fun s ↦ startAt n.unop ⋙ WithInitial.map s
  naturality n n' f := ConcreteCategory.hom_ext _ _ fun s ↦ by
    refine (congrArg (startAt n'.unop ⋙ ·) (withInitial_map_comp
      f.unop.toOrderHom.monotone.functor (s : ComposableArrows L _))).trans ?_
    exact congrArg (· ⋙ WithInitial.map (s : ComposableArrows L _)) (startAt_comp_map f.unop)

variable {L} {K : SSet.{u}} (r : nerve (WithInitial L) ⟶ K) {c : K _⦋0⦌}
  (hr : r.app _ (starVertex L) = c)

/-- The map from the nerve of `L` to the undercategory given by a map from the nerve of `L` with an
initial object adjoined. -/
@[expose]
def cosliceLift : nerve L ⟶ (cosliceModel K c : SSet.{u}) :=
  Subcomplex.lift (adjoinStar L ≫ vertexJoin.op.whiskerLeft r) (by
    rintro n _ ⟨s, rfl⟩
    refine (mem_cosliceModel_obj_iff _ _).2 (Eq.trans ?_ hr)
    refine (r.naturality_apply _ _).symm.trans (congrArg (r.app _) ?_)
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
    exact WithInitial.starInitial.hom_ext _ _)

namespace SimplexIndex

variable (L) in
/-- The simplices of the nerve of `L`, preceded by the initial object. -/
@[expose]
def coneIndex : SimplexIndex (nerve L) ⥤ SimplexIndex (nerve (WithInitial L)) :=
  map (cosliceLift (c := starVertex L) (𝟙 _) rfl) ⋙ cone _

lemma map_cosliceLift_comp_cone (r : nerve (WithInitial L) ⟶ K) :
    map (cosliceLift r rfl) ⋙ cone (r.app _ (starVertex L)) = coneIndex L ⋙ map r := (rfl)

/-- The last object of a string preceded by the initial object. -/
lemma coneIndex_comp_lastObject :
    coneIndex L ⋙ lastObject (WithInitial L) = lastObject L ⋙ WithInitial.incl := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  obtain ⟨@⟨⟨p⟩, y⟩⟩ := y
  obtain ⟨@⟨⟨n⟩, x⟩⟩ := x
  obtain ⟨⟨⟨f⟩, hf⟩⟩ := f
  change n ⟶ p at f
  obtain rfl : (nerve L).map f.op y = x := hf
  have key {k : Fin ((vertexJoin.obj p).len + 1)} (hk : k = (f.toOrderHom (Fin.last _)).succ) :
      (startAt p ⋙ WithInitial.map y).map (homOfLE (Fin.le_last k)) =
        eqToHom (congrArg (startAt p ⋙ WithInitial.map y).obj hk) ≫
          WithInitial.incl.map ((y : ComposableArrows L _).map (homOfLE (Fin.le_last _))) := by
    subst hk
    exact (startAt_comp_map_map y (Fin.le_last _)).trans (Category.id_comp _).symm
  refine (congrArg (_ ≫ ·) (key (vertexJoin_map_succ f _))).trans ?_
  refine (eqToHom_trans_assoc _ _ _).trans ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans ?_)
  refine congrArg (𝟙 _ ≫ ·) (Eq.trans ?_ (Category.comp_id _).symm)
  exact congrArg (WithInitial.incl (C := L)).map (Category.id_comp _).symm

variable (c)

/-- The cones over a family of simplices of the undercategory, with the cone point. -/
@[expose]
def coneLift (u : L ⥤ SimplexIndex (cosliceModel K c : SSet.{u})) :
    WithInitial L ⥤ SimplexIndex K :=
  WithInitial.lift (u ⋙ cone c) (fun l ↦ (coneVertex c).app (u.obj l)) fun _ _ f ↦
    ((coneVertex c).naturality (u.map f)).symm.trans (Category.id_comp _)

lemma lastVertex_coneLift_starVertex (u : L ⥤ SimplexIndex (cosliceModel K c : SSet.{u})) :
    (nerveMap (coneLift c u) ≫ lastVertex K).app _ (starVertex L) = c := by
  refine Eq.trans (congrArg ((lastVertex K).app _) ?_) (lastVertex_app_vertex c)
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  change 𝟙 (vertex c) = 𝟙 (vertex c) ≫ 𝟙 (vertex c) ≫ 𝟙 (vertex c)
  rw [Category.comp_id, Category.comp_id]

/-- The last vertices of a string of cones are the cone over the last vertices of the string. -/
lemma op_lastVerticesTransformation_coneLift
    (u : L ⥤ SimplexIndex (cosliceModel K c : SSet.{u})) (x : SimplexIndex (nerve L)) :
    Hom.op ((lastVerticesTransformation (coneLift c u)).app ((coneIndex L).obj x)) =
      Hom.op ((cone c).map ((lastVerticesTransformation u).app x)) := by
  obtain ⟨@⟨⟨n⟩, s⟩⟩ := x
  let t : ComposableArrows (WithInitial L) (vertexJoin.obj n).len := startAt n ⋙ WithInitial.map s
  let dJ : ComposableArrows SimplexCategory (vertexJoin.obj n).len :=
    ((ULiftHom.down ⋙ CategoryTheory.Functor.Elements.πOp K).mapComposableArrows _).obj
      (t ⋙ coneLift c u)
  let dL : ComposableArrows SimplexCategory n.len :=
    ((ULiftHom.down ⋙ CategoryTheory.Functor.Elements.πOp _).mapComposableArrows _).obj (s ⋙ u)
  have h : ComposableArrows.lastVertices dJ =
      vertexJoin.map (ComposableArrows.lastVertices dL) := by
    ext i : 3
    change Fin (n.len + 1 + 1) at i
    refine (ComposableArrows.lastVertices_toOrderHom_apply dJ i).trans ?_
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact (vertexJoin_map_zero _).symm
    · refine Eq.trans ?_ (vertexJoin_map_succ _ i).symm
      refine Eq.trans ?_ (congrArg Fin.succ
        (ComposableArrows.lastVertices_toOrderHom_apply dL i).symm)
      have h₁ := startAt_comp_map_map s (Fin.le_last i)
      refine (congrArg (fun φ : WithInitial.of (s.obj i) ⟶ .of (s.obj (Fin.last _)) ↦
        ((coneLift c u).map φ).down.unop.hom.unop.toOrderHom (Fin.last _)) h₁).trans ?_
      exact vertexJoin_map_succ _ (Fin.last _)
  exact congrArg Quiver.Hom.op h

/-- The map to the undercategory given by a family of cones is the last vertex map. -/
theorem cosliceLift_coneLift (u : L ⥤ SimplexIndex (cosliceModel K c : SSet.{u})) :
    cosliceLift (nerveMap (coneLift c u) ≫ lastVertex K) (lastVertex_coneLift_starVertex c u) =
      nerveMap u ≫ lastVertex _ := by
  ext ⟨n⟩ s
  refine (lastVertex_app_eq_map (coneLift c u) (ofSimplex ((adjoinStar L).app _ s))).trans ?_
  refine Eq.trans ?_ (congrArg Subtype.val (lastVertex_app_eq_map u (ofSimplex s))).symm
  exact congrArg (fun φ ↦ K.map φ (u.obj (s.obj (Fin.last _))).val.val)
    (op_lastVerticesTransformation_coneLift c u (ofSimplex s))

end SimplexIndex

variable {L₀ : Type u} [SmallCategory L₀] (i₀ : L₀ ⥤ L)

/-- The functor on categories with an initial object adjoined preserves the initial object. -/
lemma nerveMap_starVertex :
    (nerveMap (WithInitial.map i₀)).app _ (starVertex L₀) = starVertex L := (rfl)

/-- The map to the undercategory is natural in the category. -/
lemma nerveMap_comp_cosliceLift :
    nerveMap i₀ ≫ cosliceLift r hr =
      cosliceLift (nerveMap (WithInitial.map i₀) ≫ r) (c := c) hr := by
  ext ⟨n⟩ s
  exact congrArg (fun z ↦ r.app (op (vertexJoin.obj n)) (startAt n ⋙ z)) (withInitial_map_comp s i₀)

namespace SimplexIndex

include hr in
lemma map_cosliceLift_comp_cone' : map (cosliceLift r hr) ⋙ cone c = coneIndex L ⋙ map r := by
  subst hr
  rfl

/-- The simplices preceded by the initial object are natural in the category. -/
lemma coneIndex_comp_map :
    coneIndex L₀ ⋙ map (nerveMap (WithInitial.map i₀)) = map (nerveMap i₀) ⋙ coneIndex L := by
  refine (map_cosliceLift_comp_cone' _ (nerveMap_starVertex i₀)).symm.trans ?_
  exact congrArg (fun z ↦ map z ⋙ cone (starVertex L)) (nerveMap_comp_cosliceLift (𝟙 _) rfl i₀).symm

/-- The underlying map of an identification of simplices. -/
lemma op_eqToHom {X : SSet.{u}} {t t' : SimplexIndex X} (h : t = t') :
    Hom.op (eqToHom h) = eqToHom (congrArg dim h.symm) := by
  subst h
  rfl

end SimplexIndex

end SSet

end
