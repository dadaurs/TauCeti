/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Toggle

/-!
# Unfurling a map of simplicial sets along twisted arrows

Let `p : X ⟶ S` be a map of simplicial sets and let `g : Tw(T) ⟶ S` be a map from the twisted arrows
of a simplicial set `T`. An `n`-simplex of the unfurling `SSet.unfurling p g` is an `n`-simplex `t`
of `T` with a lift to `X` of the interval diagram in `S` which `g` attaches to `t`, such that
decreasing the upper endpoint of an interval gives a `p`-Cartesian edge. An edge from `x` to `y` is
thus a span `x ⟵ w ⟶ y` in `X` whose first leg is `p`-Cartesian.

For `T = corr C E` and the tautological map `Tw(T) ⟶ C` this is Barwick's unfurling construction,
which turns a fibration over `C` with pullback functors, and with pushforward functors along the
edges in `E`, into a coCartesian fibration over the correspondences.

## Main declarations

* `SSet.corr.verticalEdge`: the edge `[i, l] ⟶ [i, j]` of the intervals.
* `SSet.unfurling p g`, with its projection `SSet.unfurling.proj p g` to `T`.
* `SSet.unfurling.lift`: a map to the unfurling is a map `f : Y ⟶ T` with a lift of `Tw(f) ≫ g`
  to `X` which has Cartesian vertical edges.
* `SSet.unfurling.isPullback_map`: unfurlings are stable under base change along maps to `T`.

## References

* C. Barwick, *Spectral Mackey functors and equivariant algebraic K-theory (I)*, Section 11.
* R. Haugseng, F. Hebestreit, S. Linskens, J. Nuiten, *Two-variable fibrations, factorisation
  systems and ∞-categories of spans*.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {X Y S T T' : SSet.{u}} {m n : SimplexCategory}

namespace corr

/-- The edge from the interval `[i, l]` to the interval `[i, j]`. -/
def verticalEdge {i j l : Fin (n.len + 1)} (h : i ≤ j) (e : j ≤ l) : (shape.{u}.obj n) _⦋1⦌ :=
  nerve.edgeLE (x := interval i l (h.trans e)) (y := interval i j h) ⟨le_rfl, e⟩

/-- The edge from the interval `[i, l]` to the interval `[j, l]`. -/
def horizontalEdge {i j l : Fin (n.len + 1)} (h : i ≤ j) (e : j ≤ l) :
    (shape.{u}.obj n) _⦋1⦌ :=
  nerve.edgeLE (x := interval i l (h.trans e)) (y := interval j l e) ⟨h, le_rfl⟩

lemma shape_map_verticalEdge (θ : m ⟶ n) {i j l : Fin (m.len + 1)} (h : i ≤ j) (e : j ≤ l) :
    (shape.{u}.map θ).app _ (verticalEdge h e) =
      verticalEdge (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone e) := by
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases k <;> rfl

lemma shape_map_horizontalEdge (θ : m ⟶ n) {i j l : Fin (m.len + 1)} (h : i ≤ j) (e : j ≤ l) :
    (shape.{u}.map θ).app _ (horizontalEdge h e) =
      horizontalEdge (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone e) := by
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases k <;> rfl

/-- An interval diagram in `X` has `p`-Cartesian vertical edges if it sends the edges which
decrease the upper endpoint of an interval to `p`-Cartesian edges. -/
def HasCartesianVerticalEdges (p : X ⟶ S) (s : shape.obj n ⟶ X) : Prop :=
  ∀ ⦃i j l : Fin (n.len + 1)⦄ (h : i ≤ j) (e : j ≤ l),
    (Edge.mk' (s.app _ (verticalEdge h e))).IsCartesian p

lemma HasCartesianVerticalEdges.precomp {p : X ⟶ S} {s : shape.obj n ⟶ X}
    (hs : HasCartesianVerticalEdges p s) (θ : m ⟶ n) :
    HasCartesianVerticalEdges p (shape.map θ ≫ s) := fun i j l h e ↦ by
  have := congrArg (s.app _) (shape_map_verticalEdge θ h e)
  exact (hs (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone e)).of_edge_eq this.symm

end corr

open corr

/-- The unfurling of `p : X ⟶ S` along a map `g : Tw(T) ⟶ S`: its simplices are the simplices `t`
of `T` with a lift to `X` of the interval diagram of `t` in `S` which has `p`-Cartesian vertical
edges. -/
def unfurling (p : X ⟶ S) (g : twistedArrow.obj T ⟶ S) : SSet.{u} where
  obj n := {x : T.obj n × (shape.obj n.unop ⟶ X) //
    x.2 ≫ p = diagram g x.1 ∧ HasCartesianVerticalEdges p x.2}
  map θ := ↾fun x ↦ ⟨(T.map θ x.val.1, shape.map θ.unop ≫ x.val.2),
    by rw [Category.assoc, x.property.1]; exact (diagram_map g θ.unop x.val.1).symm,
    x.property.2.precomp θ.unop⟩
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom (T.map_id _) x.val.1
    · exact (congrArg (· ≫ x.val.2) (shape.map_id _)).trans (Category.id_comp _)
  map_comp f f' := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom (T.map_comp f f') x.val.1
    · exact (congrArg (· ≫ x.val.2) (shape.map_comp f'.unop f.unop)).trans (Category.assoc _ _ _)

namespace unfurling

variable (p : X ⟶ S) (g : twistedArrow.obj T ⟶ S)

/-- The projection of the unfurling to `T`. -/
def proj : unfurling p g ⟶ T where
  app _ := ↾fun x ↦ x.val.1
  naturality _ _ _ := rfl

variable {p g}

/-- The interval diagram in `X` of a simplex of the unfurling. -/
def shapeMap (x : (unfurling p g).obj (op n)) : shape.obj n ⟶ X := x.val.2

lemma shapeMap_comp (x : (unfurling p g).obj (op n)) :
    shapeMap x ≫ p = diagram g ((proj p g).app _ x) := x.property.1

lemma hasCartesianVerticalEdges_shapeMap (x : (unfurling p g).obj (op n)) :
    HasCartesianVerticalEdges p (shapeMap x) := x.property.2

lemma shapeMap_map (θ : m ⟶ n) (x : (unfurling p g).obj (op n)) :
    shapeMap ((unfurling p g).map θ.op x) = shape.map θ ≫ shapeMap x := rfl

lemma ext {x y : (unfurling p g).obj (op n)} (h : (proj p g).app _ x = (proj p g).app _ y)
    (h' : shapeMap x = shapeMap y) : x = y := Subtype.ext (Prod.ext h h')

variable (p g) in
/-- The tautological map from the twisted arrows of the unfurling to `X`. -/
def toTotal : twistedArrow.obj (unfurling p g) ⟶ X where
  app n := ↾fun x ↦ (shapeMap (n := Double.ord n.unop) x).app n
    (Double.chain (𝟙 (Double.ord n.unop)))
  naturality n m f := by
    ext x
    refine (congrArg ((shapeMap (n := Double.ord n.unop) x).app m) ?_).trans
      ((shapeMap (n := Double.ord n.unop) x).naturality_apply f
        (Double.chain (𝟙 (Double.ord n.unop))))
    exact Double.chain_pre f.unop (𝟙 (Double.ord n.unop))

lemma diagram_toTotal (x : (unfurling p g).obj (op n)) :
    diagram (toTotal p g) x = shapeMap x := by
  ext m s
  obtain ⟨f, rfl⟩ := Double.chainEquiv.surjective s
  refine (diagram_chain (toTotal p g) x f).trans ?_
  exact congrArg ((shapeMap x).app m)
    (show (shape.map f).app m (Double.chain (𝟙 (Double.ord m.unop))) = Double.chain f from rfl)

lemma toTotal_comp : toTotal p g ≫ p = twistedArrow.map (proj p g) ≫ g :=
  twistedArrow_hom_ext fun n x ↦ by
    rw [diagram_comp, diagram_toTotal, shapeMap_comp, diagram_map_comp]

/-- A map to the unfurling given by a map `f` to `T` and a lift of `Tw(f) ≫ g` to `X` with
Cartesian vertical edges. -/
def lift (f : Y ⟶ T) (h : twistedArrow.obj Y ⟶ X) (w : h ≫ p = twistedArrow.map f ≫ g)
    (hc : ∀ (n : SimplexCategory) (y : Y.obj (op n)), HasCartesianVerticalEdges p (diagram h y)) :
    Y ⟶ unfurling p g where
  app n := ↾fun y ↦ ⟨(f.app n y, diagram h y),
    by rw [← diagram_comp, w, diagram_map_comp], hc _ y⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext
    (Prod.ext (f.naturality_apply θ y) (diagram_map h θ.unop y))

section lift

variable (f : Y ⟶ T) (h : twistedArrow.obj Y ⟶ X) (w : h ≫ p = twistedArrow.map f ≫ g)
  (hc : ∀ (n : SimplexCategory) (y : Y.obj (op n)), HasCartesianVerticalEdges p (diagram h y))

@[reassoc (attr := simp)]
lemma lift_proj : lift f h w hc ≫ proj p g = f := rfl

lemma shapeMap_lift (y : Y.obj (op n)) : shapeMap ((lift f h w hc).app _ y) = diagram h y := rfl

@[reassoc (attr := simp)]
lemma twistedArrow_map_lift_toTotal : twistedArrow.map (lift f h w hc) ≫ toTotal p g = h :=
  twistedArrow_hom_ext fun n y ↦ by
    rw [diagram_map_comp, diagram_toTotal, shapeMap_lift]

end lift

/-- Maps to the unfurling agree if their components agree. -/
lemma hom_ext {f f' : Y ⟶ unfurling p g} (h : f ≫ proj p g = f' ≫ proj p g)
    (h' : twistedArrow.map f ≫ toTotal p g = twistedArrow.map f' ≫ toTotal p g) : f = f' := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (congr_app h (op n)) y
  · rw [← diagram_toTotal, ← diagram_toTotal, ← diagram_map_comp, ← diagram_map_comp, h']

/-- The map of unfurlings covering a map `f : T' ⟶ T`. -/
def map (p : X ⟶ S) (g : twistedArrow.obj T ⟶ S) (f : T' ⟶ T) :
    unfurling p (twistedArrow.map f ≫ g) ⟶ unfurling p g :=
  lift (proj _ _ ≫ f) (toTotal _ _) (by rw [toTotal_comp, Functor.map_comp, Category.assoc])
    fun n x ↦ by rw [diagram_toTotal]; exact hasCartesianVerticalEdges_shapeMap x

@[reassoc (attr := simp)]
lemma map_proj (f : T' ⟶ T) : map p g f ≫ proj p g = proj _ _ ≫ f := rfl

lemma shapeMap_map_app (f : T' ⟶ T) (x : (unfurling p (twistedArrow.map f ≫ g)).obj (op n)) :
    shapeMap ((map p g f).app _ x) = shapeMap x := diagram_toTotal x

@[reassoc (attr := simp)]
lemma twistedArrow_map_map_toTotal (f : T' ⟶ T) :
    twistedArrow.map (map p g f) ≫ toTotal p g = toTotal _ _ :=
  twistedArrow_map_lift_toTotal ..

/-- Unfurlings are stable under base change along maps to `T`. -/
lemma isPullback_map (p : X ⟶ S) (g : twistedArrow.obj T ⟶ S) (f : T' ⟶ T) :
    IsPullback (map p g f) (proj _ _) (proj p g) f := by
  refine ⟨⟨map_proj f⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.snd (twistedArrow.map s.fst ≫ toTotal p g) ?_ ?_) ?_ ?_ ?_⟩⟩
  · rw [Category.assoc, toTotal_comp, ← Functor.map_comp_assoc, s.condition,
      Functor.map_comp_assoc]
  · intro n x
    rw [diagram_map_comp, diagram_toTotal]
    exact hasCartesianVerticalEdges_shapeMap _
  · intro s
    refine hom_ext ?_ ?_
    · rw [Category.assoc, map_proj, lift_proj_assoc, s.condition]
    · rw [Functor.map_comp, Category.assoc, twistedArrow_map_map_toTotal,
        twistedArrow_map_lift_toTotal]
  · intro s
    exact lift_proj ..
  · intro s m h₁ h₂
    refine hom_ext (h₂.trans (lift_proj ..).symm) ?_
    rw [twistedArrow_map_lift_toTotal, ← h₁, Functor.map_comp, Category.assoc,
      twistedArrow_map_map_toTotal]

end unfurling

end SSet
