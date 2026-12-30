/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve

/-!
# Functoriality of comma simplicial sets, and strict diagrams of them

A commutative square from `f : A ⟶ B` to `f' : A' ⟶ B'` which sends the vertex `b` of `B` to `b'`
induces a map `A ×_B B_{/b} ⟶ A' ×_{B'} B'_{/b'}`. So a natural transformation `f : Y ⟶ X` of
diagrams of simplicial sets with a compatible family of vertices of `X` has a diagram of comma
simplicial sets.

## Main definitions

* `SSet.leftComma.map`: the map induced by a square.
* `SSet.leftComma.diagram`: the diagram of comma simplicial sets.
* `SSet.leftComma.diagramπ`: its projection to `Y`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

universe v u

open CategoryTheory Simplicial

namespace SSet.leftComma

section Map

variable {A B A' B' A'' B'' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}

/-- The map of comma simplicial sets induced by a commutative square. -/
noncomputable def map (α : A ⟶ A') (β : B ⟶ B') (h : α ≫ f' = f ≫ β) {b : B _⦋0⦌} {b' : B' _⦋0⦌}
    (hb : β.app _ b = b') : leftComma f b ⟶ leftComma f' b' :=
  lift (π f b ≫ α) (coconeMap f b ≫ β)
    (by rw [inr_coconeMap_assoc, const_comp, hb])
    (by rw [inl_coconeMap_assoc, Category.assoc, h])

variable {α : A ⟶ A'} {β : B ⟶ B'} (h : α ≫ f' = f ≫ β) {b : B _⦋0⦌} {b' : B' _⦋0⦌}
  (hb : β.app _ b = b')

@[reassoc (attr := simp)]
lemma map_π : map α β h hb ≫ π f' b' = π f b ≫ α :=
  lift_π _ _ _ _

@[reassoc (attr := simp)]
lemma map_map_coconeMap : join.map (map α β h hb) (𝟙 _) ≫ coconeMap f' b' = coconeMap f b ≫ β :=
  map_lift_coconeMap _ _ _ _

lemma map_id (h : 𝟙 A ≫ f = f ≫ 𝟙 B) (hb : (𝟙 B : B ⟶ B).app _ b = b) :
    map (𝟙 A) (𝟙 B) h hb = 𝟙 _ :=
  hom_ext (by rw [map_π, Category.comp_id, Category.id_comp])
    (by rw [map_map_coconeMap, join.map_id, Category.comp_id, Category.id_comp])

lemma map_comp_map {α' : A' ⟶ A''} {β' : B' ⟶ B''} (h' : α' ≫ f'' = f' ≫ β') {b'' : B'' _⦋0⦌}
    (hb' : β'.app _ b' = b'') (h'' : (α ≫ α') ≫ f'' = f ≫ β ≫ β')
    (hb'' : (β ≫ β').app _ b = b'') :
    map α β h hb ≫ map α' β' h' hb' = map (α ≫ α') (β ≫ β') h'' hb'' := by
  refine hom_ext (by simp) ?_
  have := join.map_comp (map α β h hb) (𝟙 (Δ[0] : SSet.{u})) (map α' β' h' hb') (𝟙 _)
  rw [Category.comp_id] at this
  rw [this, Category.assoc, map_map_coconeMap, map_map_coconeMap_assoc, map_map_coconeMap]

/-- The arrow of the image of a vertex is the image of its arrow. -/
lemma leg_map_edge (v : (leftComma f b) _⦋0⦌) :
    (leg ((map α β h hb).app _ v)).edge = β.app _ (leg v).edge := by
  have := join.map_comp (yonedaEquiv.symm v) (𝟙 (Δ[0] : SSet.{u})) (map α β h hb) (𝟙 _)
  rw [Category.comp_id] at this
  rw [leg_edge, leg_edge, ← yonedaEquiv_symm_comp, this, Category.assoc, map_map_coconeMap,
    ← yonedaEquiv_comp, Category.assoc, Category.assoc]

end Map

section Diagram

variable {I : Type u} [Category.{v} I] {Y X : I ⥤ SSet.{max v u}} (f : Y ⟶ X)
  (x : ∀ i, (X.obj i) _⦋0⦌) (hx : ∀ {i j : I} (g : i ⟶ j), (X.map g).app _ (x i) = x j)

/-- The diagram of comma simplicial sets of a natural transformation over a compatible family of
vertices. -/
@[expose, simps]
noncomputable def diagram : I ⥤ SSet.{max v u} where
  obj i := leftComma (f.app i) (x i)
  map g := map (Y.map g) (X.map g) (f.naturality g) (hx g)
  map_id i := by
    refine Eq.trans ?_ (map_id (f := f.app i) (b := x i) (by simp) rfl)
    congr 1 <;> simp
  map_comp g g' := by
    refine Eq.trans ?_ (map_comp_map (f.naturality g) (hx g) (f.naturality g') (hx g') (by simp)
      (by simp [hx])).symm
    congr 1 <;> simp

/-- The projection of the diagram of comma simplicial sets to the source of the natural
transformation. -/
@[expose, simps]
noncomputable def diagramπ : diagram f x hx ⟶ Y where
  app _ := π _ _
  naturality _ _ g := map_π (f.naturality g) (hx g)

end Diagram

end SSet.leftComma

end
