/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Twist
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The twisted arrow simplicial set

The twisted arrow simplicial set `SSet.twistedArrow A` of a simplicial set `A` has as `n`-simplices
the simplices `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A`, that is the `(2 n + 1)`-simplices of `A`. Its vertices are the
edges of `A`. Restriction to the two factors is a map `twistedArrow A ⟶ Aᵒᵖ ⊗ A`. If `A` is a
quasicategory, then this map is a left fibration
(`SSet.twistedArrow.leftFibration_proj` in the file `TwistedArrow/LeftFibration.lean`).

## References

* J. Lurie, *Higher Algebra*, Proposition 5.2.1.3.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 5.6.2.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplexCategory

namespace SSet

/-- The twisted arrow simplicial set of `A`: its `n`-simplices are the simplices
`⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A`. -/
@[expose]
def twistedArrow (A : SSet.{u}) : SSet.{u} := twist.op ⋙ A

namespace twistedArrow

variable (A : SSet.{u})

variable {A} in
/-- The `n`-simplices of the twisted arrow simplicial set of `A` are the `(2 n + 1)`-simplices of
`A`. -/
@[expose]
def objEquiv {n : ℕ} : (twistedArrow A) _⦋n⦌ ≃ A _⦋2 * n + 1⦌ := Equiv.refl _

variable {A} in
lemma objEquiv_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : (twistedArrow A) _⦋m⦌) :
    objEquiv ((twistedArrow A).map f.op x) = A.map (twistMap f).op (objEquiv x) :=
  rfl

lemma map_comp_op {A : SSet.{u}} {k l d : ℕ} (f : ⦋d⦌ ⟶ ⦋k⦌) (g : ⦋k⦌ ⟶ ⦋l⦌) (x : A _⦋l⦌) :
    A.map (f ≫ g).op x = A.map f.op (A.map g.op x) :=
  Functor.map_comp_apply A g.op f.op x

/-- The restriction of a simplex `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A` to the first factor. -/
@[expose]
def left : twistedArrow A ⟶ A.op where
  app n := ↾fun x ↦ opObjEquiv.symm (A.map (twistInl n.unop.len).op x)
  naturality n m f := by
    ext x
    obtain ⟨⟨n⟩⟩ := n
    obtain ⟨⟨m⟩⟩ := m
    refine opObjEquiv.injective ?_
    change A.map (twistInl m).op (A.map (twistMap f.unop).op (objEquiv x)) =
      A.map (rev.map f.unop).op (A.map (twistInl n).op (objEquiv x))
    rw [← map_comp_op, twistInl_comp_twistMap]
    exact map_comp_op _ _ _

/-- The restriction of a simplex `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A` to the second factor. -/
@[expose]
def right : twistedArrow A ⟶ A where
  app n := ↾fun x ↦ A.map (twistInr n.unop.len).op x
  naturality n m f := by
    ext x
    obtain ⟨⟨n⟩⟩ := n
    obtain ⟨⟨m⟩⟩ := m
    change A.map (twistInr m).op (A.map (twistMap f.unop).op (objEquiv x)) =
      A.map f.unop.op (A.map (twistInr n).op (objEquiv x))
    rw [← map_comp_op, twistInr_comp_twistMap, map_comp_op]

variable {A} in
lemma left_app {n : ℕ} (x : (twistedArrow A) _⦋n⦌) :
    opObjEquiv ((left A).app _ x) = A.map (twistInl n).op (objEquiv x) := rfl

variable {A} in
lemma right_app {n : ℕ} (x : (twistedArrow A) _⦋n⦌) :
    (right A).app _ x = A.map (twistInr n).op (objEquiv x) := rfl

/-- The map from the twisted arrow simplicial set of `A` to `Aᵒᵖ ⊗ A`. -/
abbrev proj : twistedArrow A ⟶ A.op ⊗ A := lift (left A) (right A)

variable {A}

/-- The map of twisted arrow simplicial sets induced by a map of simplicial sets. -/
@[expose]
def map {B : SSet.{u}} (f : A ⟶ B) : twistedArrow A ⟶ twistedArrow B :=
  Functor.whiskerLeft twist.op f

lemma objEquiv_map_app {B : SSet.{u}} (f : A ⟶ B) {n : ℕ} (x : (twistedArrow A) _⦋n⦌) :
    objEquiv ((map f).app _ x) = f.app _ (objEquiv x) := rfl

@[reassoc]
lemma map_left {B : SSet.{u}} (f : A ⟶ B) : map f ≫ left B = left A ≫ opFunctor.map f := by
  ext ⟨⟨n⟩⟩ x
  exact congrArg opObjEquiv.symm (NatTrans.naturality_apply f (twistInl n).op (objEquiv x)).symm

@[reassoc]
lemma map_right {B : SSet.{u}} (f : A ⟶ B) : map f ≫ right B = right A ≫ f := by
  ext ⟨⟨n⟩⟩ x
  exact (NatTrans.naturality_apply f (twistInr n).op (objEquiv x)).symm

end twistedArrow

end SSet
