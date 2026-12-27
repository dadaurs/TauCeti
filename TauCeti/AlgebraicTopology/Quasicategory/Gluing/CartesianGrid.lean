/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CartesianInterpolation
public import TauCeti.AlgebraicTopology.Quasicategory.WeakCategoricalEquivalence.SequentialColimit

/-!
# Gluing over cartesian grids in a quasicategory

Let `C` be a quasicategory with pullbacks and let `E₁` and `E₂` be geometric setups on `C` such
that every edge of `C` is an edge of `E₂` followed by an edge of `E₁`, and such that every edge in
`E₁ ∩ E₂` is `n`-truncated for some `n`, which may depend on the edge. We prove that restriction to
the diagonal is a weak categorical equivalence to `C` from the simplicial set of cartesian grids in
`C` whose maps in the first and second direction lie in `E₁` and `E₂`.

## Main declarations

* `TauCeti.weakCategoricalEquivalences_squareNerveInclusion_commutingSquares`: cartesian and
  commuting grids have the same diagrams.
* `TauCeti.weakCategoricalEquivalences_cartesianGrid`: cartesian grids and the quasicategory have
  the same diagrams.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorem 5.4.
-/

public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory Limits

namespace TauCeti

variable {C : SSet.{u}}

section Union

variable {R : ℕ → Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)} (hR : Monotone R)
  {R' : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)} (h : ∀ l, R l ⊆ R')

/-- The simplicial sets of grids for an increasing sequence of classes of squares. -/
private noncomputable def gridSequence : ℕ ⥤ SSet.{u} where
  obj l := squareNerve (R l)
  map f := squareNerveInclusion (hR (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The grids for the union of the classes of squares. -/
private noncomputable def gridCocone : Cocone (gridSequence hR) where
  pt := squareNerve R'
  ι := { app l := squareNerveInclusion (h l), naturality _ _ _ := rfl }

/-- A grid has finitely many squares, so that the grids for a union of an increasing sequence of
classes of squares are the colimit of the grids for the classes. -/
private noncomputable def isColimitGridCocone (h' : ∀ σ ∈ R', ∃ l, σ ∈ R l) :
    IsColimit (gridCocone hR h) :=
  evaluationJointlyReflectsColimits _ fun n ↦ Types.FilteredColimit.isColimitOf' _ _
    (fun φ ↦ by
      change (squareNerve R').obj n at φ
      choose l hl using fun x : (⦋1⦌ ⟶ n.unop) × (⦋1⦌ ⟶ n.unop) ↦ h' _ (φ.property x.1 x.2)
      obtain ⟨N, hN⟩ := Finite.exists_le l
      exact ⟨N, ⟨φ.val, fun a b ↦ hR (hN (a, b)) (hl (a, b))⟩, rfl⟩)
    fun l _ _ e ↦ ⟨l, 𝟙 l, Subtype.ext
      (congrArg (fun χ : (squareNerve R').obj n ↦ χ.val) e)⟩

end Union

variable [Quasicategory C] {E₁ E₂ : Set (C _⦋1⦌)}
  (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
  (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
  (htr : ∀ e ∈ E₁ ∩ E₂, ∃ l, e ∈ truncatedEdges C l)

omit [Quasicategory C] in
lemma levelSquares_subset_commutingSquares (l : ℕ) :
    levelSquares (C := C) E₁ E₂ l ⊆ commutingSquares E₁ E₂ :=
  Set.inter_subset_left

include hE₁ hE₂ htr in
/-- If the edges in `E₁ ∩ E₂` are truncated, so are all comparison maps. -/
lemma exists_mem_levelSquares {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : σ ∈ commutingSquares E₁ E₂) : ∃ l, σ ∈ levelSquares E₁ E₂ l := by
  obtain ⟨c, η, hc, h₁, h₂⟩ := (hasComparisonIn_inter_iff hE₂.toIsBaseChangeStable).2
    ⟨hE₁.hasComparisonIn hσ.1, hE₂.hasComparisonIn_of_edgeSnd hσ.2⟩
  obtain ⟨l, hl⟩ := htr _ ⟨h₁, h₂⟩
  exact ⟨l, hσ, c, η, hc, hl⟩

include hC hE₁ hE₂ htr in
/-- **Cartesian and commuting grids have the same diagrams.** Let `E₁` and `E₂` be geometric setups
on a quasicategory with pullbacks such that every edge in `E₁ ∩ E₂` is truncated. The inclusion of
the cartesian grids with maps in `E₁` and `E₂` into the commuting ones is a weak categorical
equivalence. -/
theorem weakCategoricalEquivalences_squareNerveInclusion_commutingSquares :
    weakCategoricalEquivalences
      (squareNerveInclusion (levelSquares_subset_commutingSquares (E₁ := E₁) (E₂ := E₂) 0)) := by
  have hR := levelSquares_mono (C := C) (E₁ := E₁) (E₂ := E₂)
  have hc := isColimitGridCocone hR levelSquares_subset_commutingSquares
    fun σ hσ ↦ exists_mem_levelSquares hE₁ hE₂ htr hσ
  have (l : ℕ) : Mono ((gridSequence hR).map (homOfLE l.le_succ)) :=
    mono_squareNerveInclusion _ (hR l.le_succ)
  refine weakCategoricalEquivalences.ι_app_zero hc fun l ↦ ?_
  exact weakCategoricalEquivalences.of_precomp (squareNerveInclusion (hR l.zero_le))
    (squareNerveInclusion (hR l.le_succ))
    (weakCategoricalEquivalences_squareNerveInclusion_truncatedEdges hC hE₁ hE₂ l)
    (weakCategoricalEquivalences_squareNerveInclusion_truncatedEdges hC hE₁ hE₂ (l + 1))

/-- **Gluing over cartesian grids.** Let `E₁` and `E₂` be geometric setups on a quasicategory `C`
with pullbacks. Suppose that every edge of `C` is an edge of `E₂` followed by an edge of `E₁`, and
that every edge in `E₁ ∩ E₂` is `n`-truncated for some `n`. Then restriction to the diagonal, from
the grids of pullback squares whose maps in the two directions lie in `E₁` and `E₂` to `C`, is a
weak categorical equivalence. -/
theorem weakCategoricalEquivalences_cartesianGrid
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
    (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), ∃ (y : C _⦋0⦌) (q : C.Edge x y) (p : C.Edge y z),
      Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E₂ ∧ p.edge ∈ E₁)
    (htr : ∀ e ∈ E₁ ∩ E₂, ∃ l, e ∈ truncatedEdges C l) :
    weakCategoricalEquivalences (squareNerveToBase
      (commutingSquares E₁ E₂ ∩ {σ | IsPullbackSquare σ})) := by
  have e : commutingSquares E₁ E₂ ∩ {σ | IsPullbackSquare σ} = levelSquares E₁ E₂ 0 :=
    congrArg (commutingSquares E₁ E₂ ∩ ·) (Set.ext fun σ ↦ (hasComparisonIn_core_iff σ).symm)
  rw [e]
  exact weakCategoricalEquivalences.comp_mem _ (squareNerveToBase (commutingSquares E₁ E₂))
    (weakCategoricalEquivalences_squareNerveInclusion_commutingSquares hC hE₁ hE₂ htr)
    (weakCategoricalEquivalences_squareNerveToBase hE₁
      (fun v ↦ hE₂.mem_of_isEquivalence _ (Edge.isEquivalence_id v))
      (fun _ _ _ _ _ _ ⟨s⟩ ↦ hE₂.mem_of_compStruct s) hfac)

end TauCeti
