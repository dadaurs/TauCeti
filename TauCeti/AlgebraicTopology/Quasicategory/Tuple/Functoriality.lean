/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Coordinate

/-!
# Functoriality of tuples

A map `f : C ⟶ D` of simplicial sets induces a map `SSet.tuple.map f : tuple C ⟶ tuple D` over
the nerve of the opposite of the category of finite pointed sets, which sends a tuple `(xᵢ)` to the
tuple `(f xᵢ)`. It is functorial in `f`, and it is computed coordinate by coordinate.

## References

* J. Lurie, *Higher Algebra*, Construction 2.4.3.1.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

namespace tuple

open finPointedOp

variable {K C D B : SSet.{u}}

/-- The map of simplicial sets of tuples induced by a map of simplicial sets. -/
def map (f : C ⟶ D) : tuple C ⟶ tuple D where
  app _ := ↾fun s ↦ ⟨s.fst, s.snd ≫ f⟩
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma map_proj (f : C ⟶ D) : map f ≫ proj D = proj C := rfl

@[simp]
lemma map_id : map (𝟙 C) = 𝟙 (tuple C) := rfl

lemma map_comp (f : C ⟶ D) (g : D ⟶ B) : map (f ≫ g) = map f ≫ map g := rfl

@[simp]
lemma proj_app_map_app (f : C ⟶ D) {n : SimplexCategoryᵒᵖ} (s : (tuple C).obj n) :
    (proj D).app n ((map f).app n s) = (proj C).app n s := rfl

lemma ev_map_app (f : C ⟶ D) {n : SimplexCategoryᵒᵖ} (s : (tuple C).obj n)
    (x : Fin (n.unop.len + 1) → ℕ) (h : IsSection ((proj C).app n s) x) :
    ev ((map f).app n s) x h = f.app n (ev s x h) := rfl

/-- The components of the image of a map of tuples are the images of its components. -/
lemma component_map_app (f : C ⟶ D) (e : (tuple C) _⦋1⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ e) a ≠ 0) :
    component ((map f).app _ e) a h = f.app _ (component e a h) := rfl

lemma evalOver_comp_map (f : C ⟶ D) (g : K ⟶ tuple C) {b : K ⟶ finPointedOp.{u}}
    (h : g ≫ proj C = b) :
    evalOver (g ≫ map f) (by rw [Category.assoc, map_proj, h]) = evalOver g h ≫ f := rfl

/-- The coordinates of the image of a cone of tuples are the images of its coordinates. -/
lemma cone_comp_map {b : join Δ[0] K ⟶ finPointedOp.{u}} {x : ℕ} (S : Coordinate b x)
    (f : C ⟶ D) (c : join Δ[0] K ⟶ tuple C) (hc : c ≫ proj C = b) :
    S.cone (c ≫ map f) (by rw [Category.assoc, map_proj, hc]) = S.cone c hc ≫ f := rfl

end tuple

end SSet
