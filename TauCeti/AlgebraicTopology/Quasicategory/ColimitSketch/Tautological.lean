/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Operators
public import TauCeti.AlgebraicTopology.SimplicialCategory.Collage

/-!
# The tautological copresheaf on multilinear functors

The objects of the simplicial category `MultilinearOperators K P` are finite sequences
`Y = (Y_1, …, Y_n)` of quasicategories. The products `Y_1 × … × Y_n` form a simplicial copresheaf on
this category: a multilinear functor from `Y` to `Z` over a map of finite pointed sets is applied to
the corresponding components.

## Main definitions

* `SSet.MultilinearOperators.tautological K P`: the simplicial copresheaf `Y ↦ Y_1 × … × Y_n`.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory EnrichedCategory SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Opposite Simplicial TauCeti

namespace SSet.MultilinearOperators

variable {ι : Type w'} (K : ι → SSet.{u}) (P : SSet.{u} → Prop)

/-- The value of a simplex of functors on a simplex. -/
@[expose]
def evalSimplex {A B : SSet.{u}} {k : SimplexCategoryᵒᵖ} (f : ((ihom A).obj B).obj k)
    (a : A.obj k) : B.obj k :=
  Functor.HomObj.app f k (𝟙 k) a

lemma map_evalSimplex {A B : SSet.{u}} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (f : ((ihom A).obj B).obj k) (a : A.obj k) :
    B.map θ (evalSimplex f a) = evalSimplex (((ihom A).obj B).map θ f) (A.map θ a) := by
  have h := ConcreteCategory.congr_hom ((show Functor.HomObj _ _ _ from f).naturality θ (𝟙 k)) a
  refine h.symm.trans ?_
  exact congrArg (fun φ ↦ Functor.HomObj.app f k' φ (A.map θ a))
    ((Category.id_comp θ).trans (Category.comp_id θ).symm)

variable {K P} in
/-- The action of a simplex of multilinear functors on a simplex of a product. -/
@[expose]
def tautologicalAct {Y Z : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    (y : (piObj Y.fam).obj k) (f : (mapping Y Z).obj k) : (piObj Z.fam).obj k :=
  fun l ↦ evalSimplex (A := piObj fun j : FinPointed.Hom.Over f.1 l ↦ Y.fam j.val) (f.2 l).val
    fun j ↦ y j.val

/-- The simplicial copresheaf of products of the members of the sequences. -/
@[expose]
def tautological : SimplicialCopresheaf (MultilinearOperators K P) where
  obj Y := piObj Y.fam
  act Y Z :=
    { app k := ↾fun x ↦ tautologicalAct x.1 x.2
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x ↦ funext fun l ↦
        (map_evalSimplex θ (A := piObj fun j : FinPointed.Hom.Over x.2.1 l ↦ Y.fam j.val)
          (x.2.2 l).val fun j ↦ x.1 j.val).symm }
  act_id Y := by
    ext k x
    rfl
  act_comp Y Z W := by
    ext k x
    rfl

end SSet.MultilinearOperators
