/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.BoxShape
public import TauCeti.CategoryTheory.Cartesianization.InterpolationMeet

/-!
# Interpolation of the marked box parameters

A simplex of the marked product of the parameter square and the shape
determines a grid in the shape. On the simultaneous boxes, every rectangle
is a meet rectangle. On the principal diagonal the grid consists of the
principal upper sets of the original square.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.28, Remark 5.29 and Lemma 5.32.
-/

@[expose] public section

noncomputable section

open CategoryTheory Cartesianization Cartesianization.Shape MonoidalCategory Simplicial SSet
  Opposite

universe u

namespace TauCeti.MarkedSSet.Box

attribute [local instance high] Preorder.smallCategory

variable {m n r s : SimplexCategory}

/-- A simplex in the product of the parameter square and the lattice. -/
abbrev Chain (n r : SimplexCategory) :=
  (params.{u}.obj n ⊗ shapes.{u}.obj n).obj (op r)

variable (z : Chain.{u} n r)

/-- The interpolated grid of upper sets. -/
def grid : Fin (r.len + 1) × Fin (r.len + 1) →o Shape (Axis.{u} n × Axis.{u} n) where
  toFun a := interpolate (z.1.obj a.2).1 (z.1.obj a.1).2 (z.2.obj a.1) (z.2.obj a.2)
  monotone' _ _ h := interpolate_mono (z.1.monotone h.2).1 (z.1.monotone h.1).2
    (z.2.monotone h.1) (z.2.monotone h.2)

@[simp]
lemma grid_self (i : Fin (r.len + 1)) : grid z (i, i) = z.2.obj i :=
  interpolate_self _ _ _

@[simp]
lemma π_grid (i j : Fin (r.len + 1)) :
    π _ (grid z (i, j)) = ((π _ (z.2.obj i)).1, (π _ (z.2.obj j)).2) :=
  π_interpolate _ _ _ _

lemma grid_map (d : n ⟶ m) (a : Fin (r.len + 1) × Fin (r.len + 1)) :
    grid (n := m) (r := r) ((params.map d ⊗ₘ shapes.map d).app _ z) a =
      Shape.map (square d) (grid z a) :=
  (map_interpolate (reindex d) _ _ _ _).symm

lemma grid_restrict (d : s ⟶ r) (i j : Fin (s.len + 1)) :
    grid (n := n) (r := s) ((params.obj n ⊗ shapes.obj n).map d.op z) (i, j) =
      grid z (d.toOrderHom i, d.toOrderHom j) := rfl

lemma grid_diagonal (d : (SSet.stdSimplex.{u}.obj n).obj (op r)) (i j : Fin (r.len + 1)) :
    grid (n := n) (r := r) ((diagonal n).app _ d) (i, j) =
      principal _ ((⟨d.down.toOrderHom i⟩, ⟨d.down.toOrderHom j⟩) : Axis n × Axis n) :=
  interpolate_principal _ _

/-- Simultaneous membership is exactly the set of interpolation bounds. -/
lemma mem_region_iff :
    z ∈ (region n).obj (op r) ↔ InBox
      ⟨fun i => (z.1.obj i).1, fun _ _ h => (z.1.monotone h).1⟩
      ⟨fun i => (z.1.obj i).2, fun _ _ h => (z.1.monotone h).2⟩
      ⟨z.2.obj, z.2.monotone⟩ := by
  refine (nerve.mem_simultaneousBoxes_iff (n := r.len) (P := Axis n) (s := z.2) z.1).trans ?_
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [nerve.le_upperSetBoxUpper_iff, mem_top_iff_π_fst_le, top_mem_iff_π_snd_le]
  rfl

/-- Interpolation on the boxes turns every rectangle into a meet square. -/
lemma grid_inf (hz : z ∈ (region n).obj (op r))
    {i i' j j' : Fin (r.len + 1)} (hi : i ≤ i') (hj : j ≤ j') :
    grid z (i, j) = grid z (i, j') ⊓ grid z (i', j) :=
  ((mem_region_iff z).mp hz).interpolate_inf hi hj

end TauCeti.MarkedSSet.Box
