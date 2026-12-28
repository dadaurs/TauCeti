/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.BoxFamily
public import TauCeti.CategoryTheory.Cartesianization.Shape

/-!
# Cosimplicial simultaneous boxes

The parameter square and the lattice of nonempty upper sets vary together
under simplex operators. Their product contains the simultaneous boxes
functorially. The principal upper sets on the diagonal give the evaluation
used in the lower square of Liu–Zheng (5.13).

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.30 and Theorem 5.1.
-/

@[expose] public section

open CategoryTheory Cartesianization MonoidalCategory Simplicial SSet

universe u

namespace TauCeti.MarkedSSet.Box

attribute [local instance high] Preorder.smallCategory

/-- A simplex axis lifted to the universe of the target quasicategory. -/
abbrev Axis (n : SimplexCategory) := ULift.{u} (Fin (n.len + 1))

variable {m n k : SimplexCategory}

/-- Reindex a simplex axis. -/
def reindex (d : m ⟶ n) : Axis.{u} m →o Axis.{u} n where
  toFun i := ⟨d.toOrderHom i.down⟩
  monotone' _ _ h := d.toOrderHom.monotone h

/-- Reindex both coordinates by the same operator. -/
def square (d : m ⟶ n) : Axis.{u} m × Axis.{u} m →o Axis.{u} n × Axis.{u} n :=
  (reindex d).prodMap (reindex d)

/-- The parameter squares. -/
def params : SimplexCategory ⥤ SSet.{u} where
  obj n := nerve (Axis n × Axis n)
  map d := nerveMap (square d).monotone.functor
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerves of the cartesianization lattices. -/
def shapes : SimplexCategory ⥤ SSet.{u} where
  obj n := nerve (Shape (Axis n × Axis n))
  map d := nerveMap (Shape.map (square d)).monotone.functor
  map_id n := by
    rw [show square.{u} (𝟙 n) = OrderHom.id from rfl, Shape.map_id]
    rfl
  map_comp {m n k} d e := by
    rw [show square.{u} (d ≫ e) = (square e).comp (square d) from rfl, Shape.map_comp]
    rfl

/-- The simultaneous boxes in each degree. -/
noncomputable abbrev region (n : SimplexCategory) :
    (params.{u}.obj n ⊗ shapes.{u}.obj n).Subcomplex :=
  nerve.simultaneousBoxes (Axis n)

lemma map_mem_region (d : m ⟶ n) {r : SimplexCategoryᵒᵖ}
    {z : (params.{u}.obj m ⊗ shapes.{u}.obj m).obj r} (h : z ∈ (region m).obj r) :
    (params.map d ⊗ₘ shapes.map d).app r z ∈ (region n).obj r := by
  obtain ⟨⟨l⟩⟩ := r
  exact (nerve.mem_simultaneousBoxes_iff _).mpr fun i j =>
    nerve.upperSetBox_reindex (reindex d) ((nerve.mem_simultaneousBoxes_iff z.1).mp h i j)

/-- The diagonal chain in the parameter square. -/
def diagOrder (n : SimplexCategory) :
    Fin (n.len + 1) →o Axis.{u} n × Axis.{u} n where
  toFun i := (⟨i⟩, ⟨i⟩)
  monotone' _ _ h := ⟨h, h⟩

/-- Pair the diagonal chain with the principal upper sets that it generates. -/
def diagonal (n : SimplexCategory) :
    SSet.stdSimplex.{u}.obj n ⟶ params.obj n ⊗ shapes.obj n where
  app _ := TypeCat.ofHom fun z ↦
    let p := (diagOrder n).comp (SSet.stdSimplex.objEquiv z).toOrderHom
    (p.monotone.functor, (Shape.principal _).monotone.comp p.monotone |>.functor)
  naturality _ _ _ := rfl

@[reassoc]
lemma diagonal_naturality (d : m ⟶ n) :
    SSet.stdSimplex.map d ≫ diagonal.{u} n =
      diagonal m ≫ (params.map d ⊗ₘ shapes.map d) := by
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine Prod.ext rfl (nerve.ext_of_isThin ?_)
  funext i
  exact (Shape.map_principal (square d)
    (diagOrder m ((SSet.stdSimplex.objEquiv z).toOrderHom i))).symm

end TauCeti.MarkedSSet.Box
