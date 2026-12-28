/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaMap
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Fibrewise comparison using comma simplicial sets

For a right fibration `p : E ⟶ C` the fibre over `x` includes into the comma
simplicial set `E ×_C C_{x/}` by pairing with the identity of `x`. This map is
left anodyne. The construction is natural in maps of right fibrations.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet

variable {E E' C : SSet.{u}} (p : E ⟶ C) (x : C _⦋0⦌)

namespace fiber

/-- Include a fibre in the comma simplicial set using the identity at the base vertex. -/
noncomputable def toComma : (fiber p x : SSet.{u}) ⟶ comma p x :=
  (comma.isPullback p x).lift (fiber p x).ι (const (coslice.idVertex x))
    (by rw [ι_comp, const_comp, coslice.π_app_idVertex])

@[reassoc (attr := simp)]
lemma toComma_π : toComma p x ≫ comma.π p x = (fiber p x).ι :=
  (comma.isPullback p x).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma toComma_toCoslice : toComma p x ≫ comma.toCoslice p x = const (coslice.idVertex x) :=
  (comma.isPullback p x).lift_snd _ _ _

/-- The fibre includes by a left anodyne extension if `p` is a right fibration. -/
theorem leftAnodyneExtensions_toComma [Quasicategory C] [RightFibration p] :
    leftAnodyneExtensions (toComma p x) := by
  have : RightFibration (comma.toCoslice p x) := .of_isPullback (comma.isPullback p x)
  have h : IsPullback (toComma p x) (stdSimplex.isTerminalObj₀.from _)
      (comma.toCoslice p x) (const (coslice.idVertex x) : Δ[0] ⟶ _) := by
    refine .of_right ?_ (by simp) (comma.isPullback p x)
    rw [toComma_π, const_comp, coslice.π_app_idVertex]
    exact isPullback p x
  exact (coslice.isInitialVertex_idVertex x).leftAnodyneExtensions_const.of_isPullback h.flip

end fiber

/-- For a map between right fibrations over a quasicategory, the map on
comma simplicial sets under a vertex is a weak equivalence exactly when the
map between the fibres over this vertex is. -/
theorem comma.isWeakHomotopyEquivalence_map_iff_fiber_map [Quasicategory C]
    [RightFibration p] {p' : E' ⟶ C} [RightFibration p'] (f : E' ⟶ E) (h : f ≫ p = p') :
    IsWeakHomotopyEquivalence (map (b := x) f h) ↔
      IsWeakHomotopyEquivalence (fiber.map f h x) := by
  symm
  refine IsWeakHomotopyEquivalence.iff_of_comm ?_
    (leftAnodyneExtensions_le_anodyneExtensions _
      (fiber.leftAnodyneExtensions_toComma p' x)).isWeakHomotopyEquivalence
    (leftAnodyneExtensions_le_anodyneExtensions _
      (fiber.leftAnodyneExtensions_toComma p x)).isWeakHomotopyEquivalence
  apply (isPullback p x).hom_ext <;> simp

end SSet
