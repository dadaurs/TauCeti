/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.BoxGrid
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Pullback

/-!
# The cartesian restriction of interpolation

On each simultaneous box, every coherent rectangle in the interpolated
grid is a pullback in the quasicategory of upper sets. Hence the marked
interpolating map restricts to the diagonal of the cartesian grid nerve.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.32.
-/

@[expose] public section

noncomputable section

open CategoryTheory Cartesianization MonoidalCategory Simplicial SSet
  Opposite CategoryTheory.Limits

universe u

namespace TauCeti.MarkedSSet.Box

attribute [local instance high] Preorder.smallCategory

variable {n r : SimplexCategory}

/-- All coherent grids in which every coordinate rectangle belongs to `T`. -/
def withSquares {C : SSet.{u}} (T : Set (Δ[1] ⊗ Δ[1] ⟶ C)) :
    (grids C).Subcomplex where
  obj r := {F | ∀ a b : ⦋1⦌ ⟶ r.unop,
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ F ∈ T}
  map d _ h a b := h (a ≫ d.unop) (b ≫ d.unop)

/-- The subcomplex of cartesian grids. -/
abbrev cartesian (C : SSet.{u}) := withSquares (C := C) {σ | IsPullbackSquare σ}

private lemma pullback_of_inf {P : Type u} [SemilatticeInf P]
    {x y z t : P} (a : x ⟶ y) (b : x ⟶ z) (f : y ⟶ t) (g : z ⟶ t)
    (e : x = y ⊓ z) : IsPullback a b f g := by
  refine ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_)
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)⟩⟩
  exact homOfLE ((le_inf (leOfHom s.fst) (leOfHom s.snd)).trans_eq e.symm)

/-- The quasicategorical pullback criterion for a grid in a meet semilattice. -/
lemma isPullbackSquare_of_inf {P : Type u} [SemilatticeInf P]
    (σ : Δ[1] ⊗ Δ[1] ⟶ nerve P)
    (e : nerveEquiv (SSet.square.vertex σ 0 0) =
      nerveEquiv (SSet.square.vertex σ 1 0) ⊓ nerveEquiv (SSet.square.vertex σ 0 1)) :
    IsPullbackSquare σ :=
  (nerve.isPullbackSquare_iff σ).mpr (pullback_of_inf _ _ _ _ e)

/-- **Liu–Zheng, Lemma 5.32.** Every rectangle in the interpolation on the
simultaneous boxes is a pullback square in the lattice nerve. -/
lemma gridMap_cartesian (z : Chain.{u} n r) (hz : z ∈ (region n).obj (op r)) :
    gridMap z ∈ (cartesian (shapes.obj n)).obj (op r) := by
  intro a b
  apply isPullbackSquare_of_inf
  erw [SSet.square.vertex_def, SSet.square.vertex_def, SSet.square.vertex_def]
  exact (grid_inf z hz (a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))
    (b.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))).trans (inf_comm _ _)

/-- The factorization of interpolation through the cartesian grids. -/
def beta (n : SimplexCategory) :
    (region.{u} n : SSet) ⟶ (cartesian (shapes.obj n) : SSet) where
  app r := TypeCat.ofHom fun z =>
    ⟨(alpha n).app r z.val, gridMap_cartesian (r := r.unop) (n := n) z.val z.property⟩
  naturality _ _ _ := rfl

@[reassoc]
lemma beta_ι (n : SimplexCategory) :
    beta.{u} n ≫ (cartesian (shapes.obj n)).ι = (region n).ι ≫ alpha n := rfl

/-- A degenerate edge in a subcomplex is already degenerate there. -/
private lemma degenerate_of_ι {X : SSet.{u}} (K : X.Subcomplex)
    (e : (K : SSet) _⦋1⦌) (x : X _⦋0⦌) (hx : X.σ 0 x = e.val) :
    ∃ y, (K : SSet).σ 0 y = e := by
  refine ⟨(K : SSet).δ 0 e, Subtype.ext ?_⟩
  change X.σ 0 (X.δ 0 e.val) = e.val
  rw [← hx]
  exact congrArg (X.σ 0) (X.δ_comp_σ_self_apply 0 x)

/-- The marked map of Lemma 5.32. -/
def markedBeta (n : SimplexCategory) :
    parameterRegion (region.{u} n) ⟶ flat.obj (cartesian (shapes.obj n) : SSet) where
  hom := beta n
  map_mem_marked {e} h := by
    obtain ⟨x, hx⟩ := (markedAlpha n).map_mem_marked (e := e.val) ⟨trivial, h⟩
    exact degenerate_of_ι _ _ x hx

@[reassoc]
lemma markedBeta_ι (n : SimplexCategory) :
    markedBeta.{u} n ≫ flat.map (cartesian (shapes.obj n)).ι =
      parameterRegionι (region n) ≫ markedAlpha n := rfl

end TauCeti.MarkedSSet.Box
