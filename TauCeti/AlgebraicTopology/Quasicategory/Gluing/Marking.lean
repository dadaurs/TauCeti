/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Cartesianization
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.EdgeRelation
import Mathlib.Order.Cover

/-!
# The maps of a cartesianization

Let `E₁` and `E₂` be geometric setups on a quasicategory `C` and let `E` be a class of edges which
contains the equivalences and is closed under composition and base change. Consider a grid in `C`
whose maps in the first and second direction lie in `E₁` and `E₂` and whose squares have their
comparison maps in `E`. Let `F` be a cartesianization of the grid, that is, an exact diagram on the
lattice of upper sets which extends it. For upper sets `U ≤ V` we show that the map
`F U ⟶ F V`

* lies in `E₁` if the greatest lower bounds of `U` and `V` have the same second coordinate;
* lies in `E₂` if they have the same first coordinate;
* lies in `E` if they are equal.

## Main declarations

* `TauCeti.comparisonSquares`: the squares with maps in `E₁` and `E₂` and comparison map in `E`.
* `TauCeti.edgeRel_of_π_snd_eq`, `TauCeti.edgeRel_of_π_fst_eq`, `TauCeti.edgeRel_of_π_eq`: the maps
  of a cartesianization.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CategoryTheory.nerve
  CategoryTheory.Cartesianization

namespace TauCeti

variable {C : SSet.{u}} {E₁ E₂ E E' : Set (C _⦋1⦌)} {n : SimplexCategory}

variable (E₁ E₂ E) in
/-- The squares whose maps in the first and second direction lie in `E₁` and `E₂` and whose
comparison map lies in `E`. -/
def comparisonSquares : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :=
  commutingSquares E₁ E₂ ∩ {σ | HasComparisonIn E σ}

lemma comparisonSquares_mono (h : E ⊆ E') :
    comparisonSquares E₁ E₂ E ⊆ comparisonSquares E₁ E₂ E' :=
  fun _ hσ ↦ ⟨hσ.1, hσ.2.mono h⟩

section

variable {F : nerve (GridShape.{u} n) ⟶ C}
  {τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C}
  (hτ : shapeInclusion n ≫ F = τ)
include hτ

/-- The squares of a cartesianization at principal upper sets are the rectangles of the grid. -/
lemma rect_comp_eq_square {i i' j j' : Fin (n.len + 1)} (hi : i ≤ i') (hj : j ≤ j') :
    (SSet.stdSimplex.map (SimplexCategory.mkOfLe i i' hi) ⊗ₘ
      SSet.stdSimplex.map (SimplexCategory.mkOfLe j j' hj)) ≫ τ =
      square (show (⟨(i, j)⟩ : ULift.{u} (Fin (n.len + 1) × Fin (n.len + 1))) ≤ ⟨(i', j)⟩ from
          ⟨hi, le_rfl⟩)
        (show (⟨(i, j)⟩ : ULift.{u} (Fin (n.len + 1) × Fin (n.len + 1))) ≤ ⟨(i, j')⟩ from
          ⟨le_rfl, hj⟩)
        (show (⟨(i', j)⟩ : ULift.{u} (Fin (n.len + 1) × Fin (n.len + 1))) ≤ ⟨(i', j')⟩ from
          ⟨le_rfl, hj⟩)
        (show (⟨(i, j')⟩ : ULift.{u} (Fin (n.len + 1) × Fin (n.len + 1))) ≤ ⟨(i', j')⟩ from
          ⟨hi, le_rfl⟩) ≫
        nerveMap (show Monotone fun x : ULift.{u} (Fin (n.len + 1) × Fin (n.len + 1)) ↦
          (⟨Shape.principal _ x.down⟩ : GridShape.{u} n) from
            fun _ _ h ↦ (Shape.principal _).monotone h).functor ≫ F := by
  rw [← hτ, shapeInclusion, reassoc_of% rect_comp_gridMap, ← Category.assoc, square_comp_nerveMap]

private lemma edgeRel_principal_fst (hR : ∀ a b : ⦋1⦌ ⟶ n,
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ commutingSquares E₁ E₂)
    ⦃x y : Fin (n.len + 1) × Fin (n.len + 1)⦄ (h : x ≤ y) (e : x.2 = y.2) :
    edgeRel F E₁ (Shape.principal _ x) (Shape.principal _ y) := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain rfl : x₂ = y₂ := e
  have := (hR (SimplexCategory.mkOfLe _ _ h.1) (SimplexCategory.mkOfLe _ _ (le_refl x₂))).1 0
  rw [rect_comp_eq_square hτ, square.edgeFst_comp_edge, edgeFst_square_zero] at this
  exact (edgeRel_principal_iff rfl h).2 this

private lemma edgeRel_principal_snd (hR : ∀ a b : ⦋1⦌ ⟶ n,
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ commutingSquares E₁ E₂)
    ⦃x y : Fin (n.len + 1) × Fin (n.len + 1)⦄ (h : x ≤ y) (e : x.1 = y.1) :
    edgeRel F E₂ (Shape.principal _ x) (Shape.principal _ y) := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain rfl : x₁ = y₁ := e
  have := (hR (SimplexCategory.mkOfLe _ _ (le_refl x₁)) (SimplexCategory.mkOfLe _ _ h.2)).2 0
  rw [rect_comp_eq_square hτ, square.edgeSnd_comp_edge, edgeSnd_square_zero] at this
  exact (edgeRel_principal_iff rfl h).2 this

variable [Quasicategory C] (hF : IsExact F)
include hF

/-- The maps of a cartesianization which preserve the second coordinate lie in `E₁`. -/
theorem edgeRel_of_π_snd_eq (hE₁ : IsGeometricSetup C E₁) (hR : ∀ a b : ⦋1⦌ ⟶ n,
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ commutingSquares E₁ E₂)
    {U V : Shape (Fin (n.len + 1) × Fin (n.len + 1))} (hUV : U ≤ V)
    (hπ : (Shape.π _ U).2 = (Shape.π _ V).2) : edgeRel F E₁ U V :=
  rel_of_π_snd_eq (isCancellative_edgeRel hE₁)
    (hF.isStableUnderBaseChangeAgainst_edgeRel hE₁.toIsBaseChangeStable _)
    (edgeRel_principal_fst hτ hR) hUV hπ

/-- The maps of a cartesianization which preserve the first coordinate lie in `E₂`. -/
theorem edgeRel_of_π_fst_eq (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
    (hR : ∀ a b : ⦋1⦌ ⟶ n,
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ commutingSquares E₁ E₂)
    {U V : Shape (Fin (n.len + 1) × Fin (n.len + 1))} (hUV : U ≤ V)
    (hπ : (Shape.π _ U).1 = (Shape.π _ V).1) : edgeRel F E₂ U V := by
  have h := hF.isStableUnderBaseChangeAgainst_edgeRel (hE₁.inter hE₂).toIsBaseChangeStable
    fun _ _ ↦ True
  refine rel_of_π_fst_eq (isCancellative_edgeRel hE₁) (isCancellative_edgeRel hE₂)
    (hF.isStableUnderBaseChangeAgainst_edgeRel hE₁.toIsBaseChangeStable _)
    (hF.isStableUnderBaseChangeAgainst_edgeRel hE₂.toIsBaseChangeStable _)
    (fun U V hU hV ↦ edgeRel_inter.1 (h U V (edgeRel_inter.2 hU) hV))
    (edgeRel_principal_fst hτ hR) (edgeRel_principal_snd hτ hR) hUV hπ

omit [Quasicategory C] in
/-- The maps of a cartesianization which preserve both coordinates lie in the class of the
comparison maps of the squares of the grid. -/
theorem edgeRel_of_π_eq (hE : IsBaseChangeStable E) (hR : ∀ a b : ⦋1⦌ ⟶ n,
    HasComparisonIn E ((SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ))
    {U V : Shape (Fin (n.len + 1) × Fin (n.len + 1))} (hUV : U ≤ V)
    (hπ : Shape.π _ U = Shape.π _ V) : edgeRel F E U V := by
  refine rel_of_π_eq (edgeRel_refl hE) (edgeRel_trans hE)
    (hF.isStableUnderBaseChangeAgainst_edgeRel hE _) (fun ⟨i, j⟩ hx hi hj ↦ ?_) hUV hπ
  obtain ⟨i', hi'⟩ := exists_covBy_of_wellFoundedLT (mt isMax_iff_eq_top.1 hi)
  obtain ⟨j', hj'⟩ := exists_covBy_of_wellFoundedLT (mt isMax_iff_eq_top.1 hj)
  refine (hF.edgeRel_strict_iff rfl hE hx (a := (i', j)) (b := (i, j')) (w := (i', j'))
    ⟨hi'.le, le_rfl⟩ ⟨le_rfl, hj'.le⟩ ⟨le_rfl, hj'.le⟩ ⟨hi'.le, le_rfl⟩ (fun z ↦ ?_)
    fun z h h' ↦ ⟨h.1, h'.2⟩).2 ?_
  · rw [Prod.lt_iff]
    exact or_congr (and_congr_left' ⟨hi'.ge_of_gt, hi'.lt.trans_le⟩)
      (and_congr_right' ⟨hj'.ge_of_gt, hj'.lt.trans_le⟩)
  · rw [← rect_comp_eq_square hτ hi'.le hj'.le]
    exact hR _ _

end

end TauCeti
