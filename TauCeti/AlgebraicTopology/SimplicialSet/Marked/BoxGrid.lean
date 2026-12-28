/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.BoxInterpolation
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.ParameterRegion

/-!
# Coherent grids on the parameter square

Interpolation is a simplicial map to the space of coherent square grids
in the lattice nerve. It is natural in the ordinal and carries marked
parameter edges to constant grids. On the diagonal it recovers the entire
grid of principal upper sets.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.28 and Remark 5.29.
-/

@[expose] public section

noncomputable section

open CategoryTheory Cartesianization Cartesianization.Shape MonoidalCategory Simplicial SSet
  Opposite

universe u

namespace TauCeti.MarkedSSet.Box

attribute [local instance high] Preorder.smallCategory

/-- Standard simplex squares, with the same operator on both axes. -/
def squares : SimplexCategory ⥤ SSet.{u} where
  obj n := SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n
  map d := SSet.stdSimplex.map d ⊗ₘ SSet.stdSimplex.map d
  map_id _ := by simp
  map_comp _ _ := by simp

/-- The unrestricted diagonal of the bisimplicial nerve of `C`. -/
abbrev grids (C : SSet.{u}) : SSet.{u} := squares.op ⋙ yoneda.obj C

variable {m n r s : SimplexCategory}

/-- A monotone rectangular diagram, regarded as a map of simplicial sets. -/
def realize {P : Type u} [Preorder P]
    (F : Fin (r.len + 1) × Fin (r.len + 1) →o P) : squares.obj r ⟶ nerve P where
  app _ := TypeCat.ofHom fun a =>
    (F.comp (a.1.down.toOrderHom.prod a.2.down.toOrderHom)).monotone.functor
  naturality _ _ _ := rfl

/-- The interpolating grid associated to a simplex of parameters. -/
def gridMap (z : Chain.{u} n r) : squares.{u}.obj r ⟶ shapes.obj n :=
  realize (r := r) (grid z)

lemma gridMap_restrict (z : Chain.{u} n r) (d : s ⟶ r) :
    gridMap (n := n) (r := s) ((params.obj n ⊗ shapes.obj n).map d.op z) =
      squares.map d ≫ gridMap z := rfl

@[reassoc]
lemma gridMap_reindex (z : Chain.{u} n r) (d : n ⟶ m) :
    gridMap z ≫ shapes.map d =
      gridMap (n := m) (r := r) ((params.map d ⊗ₘ shapes.map d).app _ z) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    nerve.ext_of_isThin ?_)
  funext i
  exact (grid_map z d (x.1.down.toOrderHom i, x.2.down.toOrderHom i)).symm

/-- The grid of principal upper sets. -/
def principalGrid (n : SimplexCategory) : squares.{u}.obj n ⟶ shapes.obj n :=
  realize (r := n) ((principal _).toOrderHom.comp
    (OrderHom.prodMap (⟨ULift.up, fun _ _ h => h⟩ : Fin (n.len + 1) →o Axis n)
      (⟨ULift.up, fun _ _ h => h⟩ : Fin (n.len + 1) →o Axis n)))

/-- Evaluating on the diagonal recovers every principal upper set. -/
lemma gridMap_diagonal (d : (SSet.stdSimplex.{u}.obj n).obj (op r)) :
    gridMap (n := n) (r := r) ((diagonal n).app _ d) =
      squares.map d.down ≫ principalGrid n := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    nerve.ext_of_isThin ?_)
  funext i
  exact grid_diagonal d (x.1.down.toOrderHom i) (x.2.down.toOrderHom i)

/-- The interpolating map on the entire parameter space. -/
def alpha (n : SimplexCategory) :
    params.{u}.obj n ⊗ shapes.obj n ⟶ grids (shapes.obj n) where
  app r := TypeCat.ofHom fun z => gridMap (n := n) (r := r.unop) z
  naturality _ _ _ := rfl

/-- Postcompose a coherent grid. -/
def post {C D : SSet.{u}} (f : C ⟶ D) : grids C ⟶ grids D :=
  Functor.whiskerLeft squares.op (yoneda.map f)

@[reassoc]
lemma alpha_naturality (d : n ⟶ m) :
    (params.map d ⊗ₘ shapes.map d) ≫ alpha.{u} m = alpha n ≫ post (shapes.map d) :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z =>
    (gridMap_reindex (n := n) (r := k.unop) z d).symm)

/-- Interpolation is independent of the parameter square whenever the
lattice chain is fixed at a vertex. -/
lemma gridMap_constant {z z' : Chain.{u} n r}
    (h : ∀ i j, z.2.obj i = z'.2.obj j) : gridMap z = gridMap z' := by
  have he : grid z = grid z' := by
    refine OrderHom.ext _ _ (funext fun a => ?_)
    change interpolate _ _ _ _ = interpolate _ _ _ _
    rw [h a.1 a.2, h a.2 a.2, interpolate_self, ← h a.2 a.1, ← h a.2 a.2, interpolate_self]
  exact congrArg (realize (r := r)) he

/-- The marked map of Construction 5.28. -/
def markedAlpha (n : SimplexCategory) :
    sharp.obj (params.{u}.obj n) ⊗ flat.obj (shapes.obj n) ⟶
      flat.obj (grids (shapes.obj n)) where
  hom := alpha n
  map_mem_marked {e} he := by
    obtain ⟨y, hy⟩ := he.2
    refine ⟨(alpha n).app _ ((params.obj n).δ 0 e.1, y), ?_⟩
    rw [← SSet.σ_naturality_apply]
    apply gridMap_constant (r := ⦋1⦌) (n := n)
    intro i j
    change (shapes.obj n |>.σ 0 y).obj i = e.2.obj j
    change (shapes.obj n).σ 0 y = e.2 at hy
    rw [← hy]
    exact congrArg y.obj (Subsingleton.elim (α := Fin 1) _ _)

end TauCeti.MarkedSSet.Box
