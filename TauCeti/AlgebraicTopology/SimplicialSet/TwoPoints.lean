/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# The discrete simplicial set on two points

We define the simplicial set `SSet.twoPoints` with exactly two vertices and no other nondegenerate
simplices, in every universe. Maps `twoPoints ⟶ Z` are pairs of vertices of `Z`. It is another
model of the boundary of the interval, in which the vertices are given by booleans.

## Main definitions

* `SSet.twoPoints`: the simplicial set.
* `SSet.twoPoints.desc`: the map given by two vertices.
* `SSet.twoPoints.uliftIso`: compatibility with universe lifts.
-/

public section

open CategoryTheory Simplicial Opposite

universe v u

namespace SSet

/-- The discrete simplicial set on two points. -/
@[expose]
def twoPoints : SSet.{u} where
  obj _ := ULift.{u} Bool
  map _ := 𝟙 _

namespace twoPoints

/-- The vertices of `twoPoints`. -/
@[expose]
def vertex (b : Bool) : twoPoints.{u} _⦋0⦌ := ULift.up b

variable {Z : SSet.{u}}

/-- The map out of `twoPoints` given by two vertices. -/
def desc (x y : Z _⦋0⦌) : twoPoints.{u} ⟶ Z where
  app n := ↾fun b : ULift Bool ↦
    Z.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (cond b.down y x)
  naturality n m f := by
    ext b
    refine .trans ?_ (ConcreteCategory.congr_hom (Z.map_comp _ f) _)
    have h : (SimplexCategory.const m.unop ⦋0⦌ 0).op =
      (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ f := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact congrArg (fun g ↦ (Z.map g) (cond b.down y x)) h

@[simp]
lemma desc_app_vertex (x y : Z _⦋0⦌) (b : Bool) :
    (desc x y).app _ (vertex b) = cond b y x := by
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact (congrArg (fun g ↦ (Z.map g) (cond b y x)) h).trans
    (ConcreteCategory.congr_hom (Z.map_id _) _)

/-- Maps out of `twoPoints` are determined by the images of the vertices. -/
lemma hom_ext {f g : twoPoints.{u} ⟶ Z}
    (h : ∀ b, f.app _ (vertex b) = g.app _ (vertex b)) : f = g := by
  ext n b
  have hn (k : twoPoints.{u} ⟶ Z) :
      k.app n b = Z.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (k.app _ (vertex b.down)) :=
    NatTrans.naturality_apply k (SimplexCategory.const n.unop ⦋0⦌ 0).op (vertex b.down)
  exact (hn f).trans ((congrArg _ (h _)).trans (hn g).symm)

/-- The map given by two distinct vertices is a monomorphism. -/
theorem mono_desc {x y : Z _⦋0⦌} (h : x ≠ y) : Mono (desc x y) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((desc x y).app n) := by
    rw [mono_iff_injective]
    intro a b hab
    have hn (c : twoPoints.{u}.obj n) :
        Z.map (SimplexCategory.const ⦋0⦌ n.unop 0).op ((desc x y).app n c) = cond c.down y x :=
      (NatTrans.naturality_apply (desc x y) (SimplexCategory.const ⦋0⦌ n.unop 0).op c).symm.trans
        (desc_app_vertex x y c.down)
    have h' := (hn a).symm.trans ((congrArg _ hab).trans (hn b))
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    cases a <;> cases b <;> first | rfl | exact (h h').elim | exact (h h'.symm).elim
  exact NatTrans.mono_of_mono_app _

instance : twoPoints.{u}.Finite :=
  have := mono_desc (Z := Δ[1]) (x := stdSimplex.obj₀Equiv.symm 0)
    (y := stdSimplex.obj₀Equiv.symm 1) fun h ↦ zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h)
  finite_of_mono (desc (Z := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1))

/-- `twoPoints` is compatible with universe lifts. -/
@[expose]
def uliftIso : uliftFunctor.{v}.obj twoPoints.{u} ≅ twoPoints.{max u v} :=
  NatIso.ofComponents (fun _ ↦
    { hom := ↾fun b : ULift (ULift Bool) ↦ (ULift.up b.down.down : ULift Bool)
      inv := ↾fun b : ULift Bool ↦ ULift.up (ULift.up b.down)
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ ↦ rfl

end twoPoints

end SSet
