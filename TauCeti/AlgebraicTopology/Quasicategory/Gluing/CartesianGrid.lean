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

Let `C` be a quasicategory with pullbacks and let `E₁` and `E₂` be geometric setups on `C`,
contained in a geometric setup `E₀` such that every edge in `E₀` is an edge of `E₂` followed by an
edge of `E₁`, and such that every edge in `E₁ ∩ E₂` is `n`-truncated for some `n`, which may depend
on the edge. We prove that restriction to the diagonal is a weak categorical equivalence from the
simplicial set of cartesian grids in `C` whose maps in the first and second direction lie in `E₁`
and `E₂` to the simplicial subset of `C` of the simplices with edges in `E₀`.

More generally the vertices of the grids and of the simplices can be restricted to those satisfying
a property which passes from the target to the source of every edge in `E₁`. The property is used to
treat grids with further directions.

## Main declarations

* `TauCeti.weakCategoricalEquivalences_squareNerveInclusion_commutingSquares`: cartesian and
  commuting grids have the same diagrams.
* `TauCeti.weakCategoricalEquivalences_cartesianGridOn`: cartesian grids and the simplices with
  edges in `E₀` have the same diagrams.
* `TauCeti.weakCategoricalEquivalences_cartesianGrid`: the case that `E₀` consists of all edges.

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

variable [Quasicategory C] {E₀ E₁ E₂ : Set (C _⦋1⦌)} {P : C _⦋0⦌ → Prop}
  (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
  (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
  (hP : ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), e.edge ∈ E₁ → P y → P x)
  (htr : ∀ e ∈ E₁ ∩ E₂, ∃ l, e ∈ truncatedEdges C l)

omit [Quasicategory C] in
lemma levelSquares_subset_commutingSquares (l : ℕ) :
    levelSquares E₁ E₂ P l ⊆ commutingSquares E₁ E₂ ∩ squaresOn P :=
  Set.inter_subset_inter_left _ Set.inter_subset_left

include hE₁ hE₂ htr in
/-- If the edges in `E₁ ∩ E₂` are truncated, so are all comparison maps. -/
lemma exists_mem_levelSquares {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : σ ∈ commutingSquares E₁ E₂ ∩ squaresOn P) : ∃ l, σ ∈ levelSquares E₁ E₂ P l := by
  obtain ⟨c, η, hc, h₁, h₂⟩ := (hasComparisonIn_inter_iff hE₂.toIsBaseChangeStable).2
    ⟨hE₁.hasComparisonIn hσ.1.1, hE₂.hasComparisonIn_of_edgeSnd hσ.1.2⟩
  obtain ⟨l, hl⟩ := htr _ ⟨h₁, h₂⟩
  exact ⟨l, ⟨hσ.1, c, η, hc, hl⟩, hσ.2⟩

include hC hE₁ hE₂ hP htr in
/-- **Cartesian and commuting grids have the same diagrams.** Let `E₁` and `E₂` be geometric setups
on a quasicategory with pullbacks such that every edge in `E₁ ∩ E₂` is truncated. Let `P` be a
property of vertices which passes from the target to the source of every edge in `E₁`. For grids
with maps in `E₁` and `E₂` and vertices satisfying `P`, the inclusion of the cartesian grids into
the commuting ones is a weak categorical equivalence. -/
theorem weakCategoricalEquivalences_squareNerveInclusion_commutingSquares :
    weakCategoricalEquivalences (squareNerveInclusion
      (levelSquares_subset_commutingSquares (E₁ := E₁) (E₂ := E₂) (P := P) 0)) := by
  have hR := levelSquares_mono (E₁ := E₁) (E₂ := E₂) (P := P)
  have hc := isColimitGridCocone hR levelSquares_subset_commutingSquares
    fun σ hσ ↦ exists_mem_levelSquares hE₁ hE₂ htr hσ
  have (l : ℕ) : Mono ((gridSequence hR).map (homOfLE l.le_succ)) :=
    mono_squareNerveInclusion _ (hR l.le_succ)
  refine weakCategoricalEquivalences.ι_app_zero hc fun l ↦ ?_
  exact weakCategoricalEquivalences.of_precomp (squareNerveInclusion (hR l.zero_le))
    (squareNerveInclusion (hR l.le_succ))
    (weakCategoricalEquivalences_squareNerveInclusion_truncatedEdges hC hE₁ hE₂ hP l)
    (weakCategoricalEquivalences_squareNerveInclusion_truncatedEdges hC hE₁ hE₂ hP (l + 1))

variable (E₁ E₂ P) in
/-- The pullback squares with maps in `E₁` and `E₂` and vertices satisfying `P`. -/
def cartesianSquaresOn : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :=
  (commutingSquares E₁ E₂ ∩ {σ | IsPullbackSquare σ}) ∩ squaresOn P

omit [Quasicategory C] in
lemma mem_cartesianSquaresOn_iff {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} :
    σ ∈ cartesianSquaresOn E₁ E₂ P ↔ (((∀ b, (square.edgeFst σ b).edge ∈ E₁) ∧
      ∀ a, (square.edgeSnd σ a).edge ∈ E₂) ∧ IsPullbackSquare σ) ∧
      ∀ a b, P (square.vertex σ a b) :=
  Iff.rfl

lemma cartesianSquaresOn_eq_levelSquares :
    cartesianSquaresOn E₁ E₂ P = levelSquares E₁ E₂ P 0 :=
  congrArg (commutingSquares E₁ E₂ ∩ · ∩ squaresOn P)
    (Set.ext fun σ ↦ (hasComparisonIn_core_iff σ).symm)

variable (hE₀ : IsGeometricSetup C E₀) (hE₀' : E₁ ⊆ E₀) (hE₀'' : E₂ ⊆ E₀)

omit [Quasicategory C] in
include hE₀ hE₀' hE₀'' in
/-- The diagonal of a cartesian grid with maps in `E₁` and `E₂` has maps in `E₀`. -/
lemma range_squareNerveToBase_cartesianSquaresOn_le :
    Subcomplex.range (squareNerveToBase (cartesianSquaresOn E₁ E₂ P)) ≤ gridBase E₀ P :=
  le_trans (Subfunctor.range_comp_le (squareNerveInclusion (R := cartesianSquaresOn E₁ E₂ P)
    (R' := commutingSquares E₁ E₂ ∩ squaresOn P)
    (Set.inter_subset_inter_left _ Set.inter_subset_left)) (squareNerveToBase _))
    (range_squareNerveToBase_le hE₀ hE₀' hE₀'')

include hC hE₁ hE₂ hP htr in
/-- **Gluing over cartesian grids.** Let `E₀`, `E₁` and `E₂` be geometric setups on a quasicategory
`C` with pullbacks, with `E₁` and `E₂` contained in `E₀`. Suppose that every edge in `E₀` is an edge
of `E₂` followed by an edge of `E₁`, and that every edge in `E₁ ∩ E₂` is `n`-truncated for some `n`.
Let `P` be a property of vertices which passes from the target to the source of every edge in `E₁`.
Then restriction to the diagonal, from the grids of pullback squares whose maps in the two
directions lie in `E₁` and `E₂` and whose vertices satisfy `P`, to the simplices of `C` with edges
in `E₀` and vertices satisfying `P`, is a weak categorical equivalence. -/
theorem weakCategoricalEquivalences_cartesianGridOn
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E₂ ∧ p.edge ∈ E₁) :
    weakCategoricalEquivalences (Subcomplex.lift
      (squareNerveToBase (cartesianSquaresOn E₁ E₂ P))
        (range_squareNerveToBase_cartesianSquaresOn_le hE₀ hE₀' hE₀'')) := by
  have h : weakCategoricalEquivalences (squareNerveInclusion
      (R := cartesianSquaresOn E₁ E₂ P) (R' := commutingSquares E₁ E₂ ∩ squaresOn P)
      (Set.inter_subset_inter_left _ Set.inter_subset_left)) := by
    suffices ∀ (R : Set _) (_ : R = levelSquares E₁ E₂ P 0)
        (h : R ⊆ commutingSquares E₁ E₂ ∩ squaresOn P),
        weakCategoricalEquivalences (squareNerveInclusion h) from
      this _ cartesianSquaresOn_eq_levelSquares _
    rintro _ rfl _
    exact weakCategoricalEquivalences_squareNerveInclusion_commutingSquares hC hE₁ hE₂ hP htr
  exact weakCategoricalEquivalences.comp_mem _ _ h
    (weakCategoricalEquivalences_squareNerveToBase hE₁ hE₀ hE₀' hE₀''
      (fun v ↦ hE₂.mem_of_isEquivalence _ (Edge.isEquivalence_id v))
      (fun _ _ _ _ _ _ ⟨s⟩ ↦ hE₂.mem_of_compStruct s) hfac hP)

include hC hE₁ hE₂ htr in
/-- **Gluing over cartesian grids, for all maps.** Let `E₁` and `E₂` be geometric setups on a
quasicategory `C` with pullbacks. Suppose that every edge of `C` is an edge of `E₂` followed by an
edge of `E₁`, and that every edge in `E₁ ∩ E₂` is `n`-truncated for some `n`. Then restriction to
the diagonal, from the grids of pullback squares whose maps in the two directions lie in `E₁` and
`E₂` to `C`, is a weak categorical equivalence. -/
theorem weakCategoricalEquivalences_cartesianGrid
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), ∃ (y : C _⦋0⦌) (q : C.Edge x y) (p : C.Edge y z),
      Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E₂ ∧ p.edge ∈ E₁) :
    weakCategoricalEquivalences (squareNerveToBase
      (commutingSquares E₁ E₂ ∩ {σ | IsPullbackSquare σ})) := by
  have hE₀ : IsGeometricSetup C Set.univ := isGeometricSetup_univ_iff.2 hC
  have h := weakCategoricalEquivalences_cartesianGridOn (P := fun _ ↦ True) hC hE₁ hE₂
    (fun _ _ _ _ _ ↦ trivial) htr hE₀ (Set.subset_univ _) (Set.subset_univ _)
    fun _ _ m _ ↦ hfac m
  have hD : gridBase (C := C) Set.univ (fun _ ↦ True) = ⊤ :=
    top_le_iff.1 (by
      rw [← Subcomplex.range_eq_top (𝟙 C)]
      exact (range_le_gridBase_iff _).2 ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
  have : IsIso (gridBase (C := C) Set.univ (fun _ ↦ True)).ι := by rw [hD]; infer_instance
  have h' := weakCategoricalEquivalences.comp_mem _ (gridBase (C := C) Set.univ _).ι h
    (weakCategoricalEquivalences.of_isIso _)
  have e : cartesianSquaresOn (C := C) E₁ E₂ (fun _ ↦ True) =
      commutingSquares E₁ E₂ ∩ {σ | IsPullbackSquare σ} :=
    Set.inter_eq_left.2 fun _ _ _ _ ↦ trivial
  rw [Subcomplex.lift_ι] at h'
  rwa [e] at h'

end TauCeti
