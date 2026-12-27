/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.SquareComparison
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.EdgeRelation
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ExactExtension

/-!
# Truncated edges

Let `C` be a quasicategory with pullbacks. An edge of `C` is `(-2)`-truncated if it is an
equivalence, and it is `(n + 1)`-truncated if its diagonal is `n`-truncated. We show that the
`n`-truncated edges contain the equivalences and are closed under composition and base change.

The main point is the following statement about a class `E` with these closure properties. Let
`d ⟶ u ×_j v` be a map in `E` and let `j ⟶ w` be a map whose diagonal is in `E`. Then the map
`d ⟶ u ×_w v` is in `E`, since `u ×_j v ⟶ u ×_w v` is a base change of the diagonal. We obtain this
and the base change of diagonals by extending diagrams on explicit finite partially ordered sets to
exact diagrams.

## Main declarations

* `SSet.truncatedEdges`: the classes of truncated edges.
* `SSet.HasComparisonIn.of_diagonal`: composition of comparison maps.
* `SSet.HasComparisonIn.diagonal_of_isPullbackSquare`: base change of diagonals.
* `SSet.isBaseChangeStable_truncatedEdges`: closure under composition and base change.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.6.15.
* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite CategoryTheory.Cartesianization MonoidalCategory
  CategoryTheory.nerve

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

namespace truncatedEdge

/-- The points `d`, `u₀`, `v₀`, `u`, `v`, `j`, `j₁`, `j₂` and `w`, in this order. -/
private structure Nine where
  /-- The index of a point. -/
  val : Fin 9
deriving DecidableEq

namespace Nine

private instance : Fintype Nine := Fintype.ofEquiv (Fin 9) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The points above a given one. -/
private def up : Fin 9 → List (Fin 9) :=
  ![[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 3, 5, 6, 7, 8], [2, 4, 5, 6, 7, 8], [3, 6, 8], [4, 7, 8],
    [5, 6, 7, 8], [6, 8], [7, 8], [8]]

private instance : LE Nine := ⟨fun a b ↦ b.val ∈ up a.val⟩

private instance : DecidableLE Nine := fun a b ↦ inferInstanceAs (Decidable (b.val ∈ up a.val))

private instance : PartialOrder Nine where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

private instance : DecidableLT Nine := fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

private instance : OrderTop Nine where
  top := ⟨8⟩
  le_top := by decide

/-- The diagram on nine points which takes the values `d`, `u`, `v`, `u`, `v`, `j`, `j`, `j`
and `w`. -/
private def toFun {P : Type u} (d u v j w : P) (x : ULift.{u} Nine) : P :=
  ![d, u, v, u, v, j, j, j, w] x.down.val

private lemma monotone_toFun {P : Type u} [Preorder P] {d u v j w : P} (hdu : d ≤ u) (hdv : d ≤ v)
    (huj : u ≤ j) (hvj : v ≤ j) (hjw : j ≤ w) : Monotone (toFun d u v j w) := by
  have hdj := hdu.trans huj
  have hdw := hdj.trans hjw
  have huw := huj.trans hjw
  have hvw := hvj.trans hjw
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h
  have h : b ∈ up a := h
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd h (by decide)
      | exact le_rfl
      | assumption

end Nine

/-- The points `j'`, `j'₁`, `j'₂`, `w'`, `j`, `j₁`, `j₂` and `w`, in this order. -/
private structure Eight where
  /-- The index of a point. -/
  val : Fin 8
deriving DecidableEq

namespace Eight

private instance : Fintype Eight := Fintype.ofEquiv (Fin 8) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The points above a given one. -/
private def up : Fin 8 → List (Fin 8) :=
  ![[0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 5, 7], [2, 3, 6, 7], [3, 7], [4, 5, 6, 7], [5, 7], [6, 7], [7]]

private instance : LE Eight := ⟨fun a b ↦ b.val ∈ up a.val⟩

private instance : DecidableLE Eight := fun a b ↦ inferInstanceAs (Decidable (b.val ∈ up a.val))

private instance : PartialOrder Eight where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

private instance : DecidableLT Eight := fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

private instance : OrderTop Eight where
  top := ⟨7⟩
  le_top := by decide

/-- The diagram on eight points which takes the values `j'`, `j'`, `j'`, `w'`, `j`, `j`, `j`
and `w`. -/
private def toFun {P : Type u} (j' w' j w : P) (x : ULift.{u} Eight) : P :=
  ![j', j', j', w', j, j, j, w] x.down.val

private lemma monotone_toFun {P : Type u} [Preorder P] {j' w' j w : P} (h : j' ≤ w') (h' : j' ≤ j)
    (hw' : w' ≤ w) (hw : j ≤ w) : Monotone (toFun j' w' j w) := by
  have h'' := h.trans hw'
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h
  have h : b ∈ up a := h
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd h (by decide)
      | exact le_rfl
      | assumption

end Eight

end truncatedEdge

variable (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
  (hE : IsBaseChangeStable E) {P : Type u} [PartialOrder P] (F : nerve P ⟶ C)

open truncatedEdge in
include hC hE in
/-- **Composition of comparison maps.** Let `d ≤ u, v ≤ j ≤ w`. If the comparison map
`d ⟶ u ×_j v` and the diagonal `j ⟶ j ×_w j` belong to a class which contains the equivalences and
is closed under composition and base change, then so does the comparison map `d ⟶ u ×_w v`. -/
theorem HasComparisonIn.of_diagonal {d u v j w : P} (hdu : d ≤ u) (hdv : d ≤ v)
    (huj : u ≤ j) (hvj : v ≤ j) (hjw : j ≤ w)
    (h : HasComparisonIn E (square hdu hdv huj hvj ≫ F))
    (hj : HasComparisonIn E (square (le_refl j) (le_refl j) hjw hjw ≫ F)) :
    HasComparisonIn E (square hdu hdv (huj.trans hjw) (hvj.trans hjw) ≫ F) := by
  have hm := Nine.monotone_toFun hdu hdv huj hvj hjw
  obtain ⟨G, hG, hGf⟩ := exists_isExact_extension hC (nerveMap hm.functor ≫ F)
  have step {t a b c : Nine} (h₁ : t ≤ a) (h₂ : t ≤ b) (h₃ : a ≤ c) (h₄ : b ≤ c)
      (hs : ∀ z, t < z ↔ a ≤ z ∨ b ≤ z) (hc : ∀ z, a ≤ z → b ≤ z → c ≤ z) H (hx : t ≠ ⊤) :
      edgeRel G E (Shape.principal _ t) (Shape.strict t hx) :=
    (hG.edgeRel_strict_iff_map hm hGf hE h₁ h₂ h₃ h₄ hs hc hx).2 H
  have h₁ : (⟨0⟩ : Nine) ≤ ⟨3⟩ := by decide
  have h₂ : (⟨0⟩ : Nine) ≤ ⟨4⟩ := by decide
  have h₃ : (⟨3⟩ : Nine) ≤ ⟨8⟩ := by decide
  have h₄ : (⟨4⟩ : Nine) ≤ ⟨8⟩ := by decide
  exact (hG.hasComparisonIn_square_map_iff hm hGf hE h₁ h₂ h₃ h₄ (by decide)).2 (by
      refine hG.edgeRel_of_generators hE (le_inf ((Shape.principal _).monotone h₁)
        ((Shape.principal _).monotone h₂)) ?_
      rintro ⟨x⟩ - hx
      have hx : ¬ ((⟨3⟩ : Nine) ≤ ⟨x⟩ ∨ (⟨4⟩ : Nine) ≤ ⟨x⟩) := hx
      fin_cases x
      · exact step (a := ⟨1⟩) (b := ⟨2⟩) (c := ⟨5⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) h
      · exact step (a := ⟨3⟩) (b := ⟨5⟩) (c := ⟨6⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) ((isPullbackSquare_square_self F huj).hasComparisonIn hE)
      · exact step (a := ⟨4⟩) (b := ⟨5⟩) (c := ⟨7⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) ((isPullbackSquare_square_self F hvj).hasComparisonIn hE)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact step (a := ⟨6⟩) (b := ⟨7⟩) (c := ⟨8⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hj
      all_goals exact absurd hx (by decide))

open truncatedEdge in
include hC hE in
/-- **Base change of diagonals.** If the diagonal of `j ⟶ w` belongs to a class which contains the
equivalences and is closed under composition and base change, then so does the diagonal of every
base change `j' ⟶ w'`. -/
theorem HasComparisonIn.diagonal_of_isPullbackSquare {j' w' j w : P} (h : j' ≤ w') (h' : j' ≤ j)
    (hw' : w' ≤ w) (hw : j ≤ w) (hp : IsPullbackSquare (square h h' hw' hw ≫ F))
    (hj : HasComparisonIn E (square (le_refl j) (le_refl j) hw hw ≫ F)) :
    HasComparisonIn E (square (le_refl j') (le_refl j') h h ≫ F) := by
  have hm := Eight.monotone_toFun h h' hw' hw
  obtain ⟨G, hG, hGf⟩ := exists_isExact_extension hC (nerveMap hm.functor ≫ F)
  have hE₀ := (isGeometricSetup_core (C := C)).toIsBaseChangeStable
  let p (i : Fin 8) := Shape.principal Eight ⟨i⟩
  have hle {a b : Fin 8} (h : (⟨a⟩ : Eight) ≤ ⟨b⟩) : p a ≤ p b := (Shape.principal _).monotone h
  -- The value at `j'` is the pullback of `w'` and `j`.
  have h₀ : edgeRel G E (p 0) (p 3 ⊓ p 4) :=
    (hG.hasComparisonIn_square_map_iff hm hGf hE (w := ⟨7⟩) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1 (hp.hasComparisonIn hE)
  -- The base change of the diagonal of `j ⟶ w`.
  have h₁ : edgeRel G E (p 3 ⊓ p 4) ((p 3 ⊓ p 5) ⊓ (p 3 ⊓ p 6)) := by
    refine hG.edgeRel_of_generators hE (le_inf (inf_le_inf_left _ (hle (by decide)))
      (inf_le_inf_left _ (hle (by decide)))) ?_
    rintro ⟨x⟩ (hx : (⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨4⟩ : Eight) ≤ ⟨x⟩)
      (hx' : ¬ (((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨5⟩ : Eight) ≤ ⟨x⟩) ∨
        ((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨6⟩ : Eight) ≤ ⟨x⟩)))
    obtain rfl : x = 4 := by revert x; decide
    exact fun hx ↦ (hG.edgeRel_strict_iff_map hm hGf hE (a := ⟨5⟩) (b := ⟨6⟩) (w := ⟨7⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx).2 hj
  -- The two copies of `j'` are the pullbacks of `w'` and the two copies of `j`.
  have h₂ : edgeRel G (C.core.obj (op ⦋1⦌)) (p 1 ⊓ p 2) ((p 3 ⊓ p 5) ⊓ (p 3 ⊓ p 6)) := by
    refine hG.edgeRel_of_generators hE₀ (inf_le_inf
      (le_inf (hle (by decide)) (hle (by decide))) (le_inf (hle (by decide)) (hle (by decide)))) ?_
    rintro ⟨x⟩ (hx : (⟨1⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨2⟩ : Eight) ≤ ⟨x⟩)
      (hx' : ¬ (((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨5⟩ : Eight) ≤ ⟨x⟩) ∨
        ((⟨3⟩ : Eight) ≤ ⟨x⟩ ∨ (⟨6⟩ : Eight) ≤ ⟨x⟩)))
    obtain rfl | rfl : x = 1 ∨ x = 2 := by revert x; decide
    · exact fun hx ↦ (hG.edgeRel_strict_iff_map hm hGf hE₀ (a := ⟨3⟩) (b := ⟨5⟩) (w := ⟨7⟩)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx).2
          (hp.hasComparisonIn hE₀)
    · exact fun hx ↦ (hG.edgeRel_strict_iff_map hm hGf hE₀ (a := ⟨3⟩) (b := ⟨6⟩) (w := ⟨7⟩)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx).2
          (hp.hasComparisonIn hE₀)
  refine (hG.hasComparisonIn_square_map_iff hm hGf hE (t := ⟨0⟩) (x := ⟨1⟩) (y := ⟨2⟩)
    (w := ⟨3⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2 ?_
  refine edgeRel_of_edgeRel_core hE (le_inf (hle (by decide)) (hle (by decide))) (inf_le_inf
      (le_inf (hle (by decide)) (hle (by decide))) (le_inf (hle (by decide)) (hle (by decide)))) h₂
    (edgeRel_trans hE (le_inf (hle (by decide)) (hle (by decide)))
      (le_inf (inf_le_inf_left _ (hle (by decide))) (inf_le_inf_left _ (hle (by decide)))) h₀ h₁)

omit [Quasicategory C] in
/-- The square with vertices `j`, `j`, `j` and `w` in a diagram on a poset is the diagonal square of
the edge from `j` to `w`. -/
lemma square_diagonal_eq {j w : P} (h : j ≤ w) :
    square.diagonal (SSet.yonedaEquiv.symm (F.app _ (leEdge h).edge)) =
      square (le_refl j) (le_refl j) h h ≫ F := by
  have e : square.diagonal (SSet.yonedaEquiv.symm (leEdge h).edge) =
      square (le_refl j) (le_refl j) h h := by
    have h₀ := square.edgeFst_diagonal_zero_edge (SSet.yonedaEquiv.symm (leEdge h).edge)
    have h₁ := square.edgeFst_diagonal_one_edge (SSet.yonedaEquiv.symm (leEdge h).edge)
    rw [Equiv.apply_symm_apply] at h₀ h₁
    refine eq_square _ _ _ _ ?_ ?_ ?_ ?_
    · exact congrArg nerveEquiv ((square.edgeFst _ 0).src_eq.symm.trans (congrArg _ h₀))
    · exact congrArg nerveEquiv ((square.edgeFst _ 0).tgt_eq.symm.trans (congrArg _ h₀))
    · exact congrArg nerveEquiv ((square.edgeFst _ 1).src_eq.symm.trans (congrArg _ h₁))
    · exact congrArg nerveEquiv ((square.edgeFst _ 1).tgt_eq.symm.trans (congrArg _ h₁))
  rw [← e, square.diagonal_def, square.diagonal_def, ← SSet.yonedaEquiv_symm_comp, Category.assoc]

variable (C) in
/-- The class of `(n - 2)`-truncated edges of a quasicategory with pullbacks: an edge is
`(-2)`-truncated if it is an equivalence, and `(n - 1)`-truncated if its diagonal is
`(n - 2)`-truncated. -/
def truncatedEdges : ℕ → Set (C _⦋1⦌)
  | 0 => C.core.obj (op ⦋1⦌)
  | n + 1 => {f | HasComparisonIn (truncatedEdges n) (square.diagonal (SSet.yonedaEquiv.symm f))}

omit [Quasicategory C] in
lemma truncatedEdges_zero : truncatedEdges C 0 = C.core.obj (op ⦋1⦌) := rfl

omit [Quasicategory C] in
lemma mem_truncatedEdges_succ_iff {n : ℕ} {f : C _⦋1⦌} : f ∈ truncatedEdges C (n + 1) ↔
    HasComparisonIn (truncatedEdges C n) (square.diagonal (SSet.yonedaEquiv.symm f)) :=
  Iff.rfl

omit [Quasicategory C] in
lemma app_leEdge_mem_truncatedEdges_succ_iff {n : ℕ} {j w : P} (h : j ≤ w) :
    F.app _ (leEdge h).edge ∈ truncatedEdges C (n + 1) ↔
      HasComparisonIn (truncatedEdges C n) (square (le_refl j) (le_refl j) h h ≫ F) := by
  rw [mem_truncatedEdges_succ_iff, square_diagonal_eq]

lemma truncatedEdges_subset_succ (n : ℕ) : truncatedEdges C n ⊆ truncatedEdges C (n + 1) := by
  induction n with
  | zero =>
    intro f hf
    refine isGeometricSetup_core.hasComparisonIn fun i ↦ ?_
    fin_cases i
    · refine Set.mem_of_eq_of_mem (square.edgeFst_diagonal_zero_edge _) ?_
      exact (Edge.edge_mem_core_iff (Edge.id _)).2 (Edge.isEquivalence_id _)
    · refine Set.mem_of_eq_of_mem (square.edgeFst_diagonal_one_edge _) ?_
      rwa [Equiv.apply_symm_apply]
  | succ n ih => exact fun f hf ↦ hf.mono ih

lemma truncatedEdges_mono : Monotone (truncatedEdges C) :=
  monotone_nat_of_le_succ truncatedEdges_subset_succ

omit [Quasicategory C] in
/-- Every 2-simplex is a diagram on a linear order. -/
private lemma exists_diagram_of_compStruct {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z}
    {h : C.Edge x z} (s : Edge.CompStruct f g h) :
    ∃ F : nerve (ULift.{u} (Fin 3)) ⟶ C,
      F.app _ (leEdge (show (⟨0⟩ : ULift.{u} (Fin 3)) ≤ ⟨1⟩ by decide)).edge = f.edge ∧
      F.app _ (leEdge (show (⟨1⟩ : ULift.{u} (Fin 3)) ≤ ⟨2⟩ by decide)).edge = g.edge ∧
      F.app _ (leEdge (show (⟨0⟩ : ULift.{u} (Fin 3)) ≤ ⟨2⟩ by decide)).edge = h.edge := by
  have key (i : Fin 3) {a b : ULift.{u} (Fin 3)} (hab : a ≤ b)
      (h : (stdSimplex.isoNerve 2).inv.app _ (leEdge hab).edge =
        SSet.yonedaEquiv (stdSimplex.δ.{u} i)) :
      ((stdSimplex.isoNerve 2).inv ≫ SSet.yonedaEquiv.symm s.simplex).app _ (leEdge hab).edge =
        C.δ i s.simplex := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h, ← SSet.yonedaEquiv_comp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  refine ⟨(stdSimplex.isoNerve 2).inv ≫ SSet.yonedaEquiv.symm s.simplex,
    (key 2 _ ?_).trans s.d₂, (key 0 _ ?_).trans s.d₀, (key 1 _ ?_).trans s.d₁⟩
  all_goals
    refine stdSimplex.ext _ _ fun i ↦ ?_
    fin_cases i <;> rfl

omit [Quasicategory C] in
/-- Every square is a diagram on a product of two linear orders. -/
private lemma exists_diagram_of_square (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    ∃ F : nerve (ULift.{u} (Fin 2 × Fin 2)) ⟶ C,
      square (show (⟨(0, 0)⟩ : ULift.{u} (Fin 2 × Fin 2)) ≤ ⟨(1, 0)⟩ from
          (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))
        (show (⟨(0, 0)⟩ : ULift.{u} (Fin 2 × Fin 2)) ≤ ⟨(0, 1)⟩ from
          (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))
        (show (⟨(1, 0)⟩ : ULift.{u} (Fin 2 × Fin 2)) ≤ ⟨(1, 1)⟩ from
          (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))
        (show (⟨(0, 1)⟩ : ULift.{u} (Fin 2 × Fin 2)) ≤ ⟨(1, 1)⟩ from
          (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1))) ≫ F = σ := by
  let p : nerve (ULift.{u} (Fin 2 × Fin 2)) ⟶ Δ[1] :=
    nerveMap (show Monotone fun x : ULift.{u} (Fin 2 × Fin 2) ↦ (⟨x.down.1⟩ : ULift.{u} (Fin 2))
      from fun _ _ h ↦ h.1).functor ≫ (stdSimplex.isoNerve 1).inv
  let q : nerve (ULift.{u} (Fin 2 × Fin 2)) ⟶ Δ[1] :=
    nerveMap (show Monotone fun x : ULift.{u} (Fin 2 × Fin 2) ↦ (⟨x.down.2⟩ : ULift.{u} (Fin 2))
      from fun _ _ h ↦ h.2).functor ≫ (stdSimplex.isoNerve 1).inv
  refine ⟨CartesianMonoidalCategory.lift p q ≫ σ, ?_⟩
  rw [← Category.assoc]
  refine Eq.trans (congrArg (· ≫ σ) ?_) (Category.id_comp σ)
  have h₁ (a b : Fin 2) : (square.vertex (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) a b).1 0 = a := by
    rw [square.vertex_def, Category.comp_id]
    fin_cases a <;> rfl
  have h₂ (a b : Fin 2) : (square.vertex (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) a b).2 0 = b := by
    rw [square.vertex_def, Category.comp_id]
    fin_cases b <;> rfl
  have h (t : Δ[1] ⊗ Δ[1] ⟶ nerve (ULift.{u} (Fin 2 × Fin 2))) (a b : Fin 2) :
      nerveEquiv (t.app _ (square.vertex (𝟙 _) a b)) = nerveEquiv (square.vertex t a b) := by
    rw [← square.vertex_comp, Category.id_comp]
  ext : 1
  all_goals
    refine stdSimplex.hom_ext fun x ↦ stdSimplex.ext _ _ fun k ↦ ?_
    obtain ⟨a, b, rfl⟩ := square.exists_vertex_id_eq x
    obtain rfl := Fin.fin_one_eq_zero k
  · refine (congrArg (fun t : ULift.{u} (Fin 2 × Fin 2) ↦ t.down.1)
      ((h _ a b).trans (nerveEquiv_vertex_square _ _ _ _ a b))).trans (Eq.trans ?_ (h₁ a b).symm)
    fin_cases a <;> fin_cases b <;> rfl
  · refine (congrArg (fun t : ULift.{u} (Fin 2 × Fin 2) ↦ t.down.2)
      ((h _ a b).trans (nerveEquiv_vertex_square _ _ _ _ a b))).trans (Eq.trans ?_ (h₂ a b).symm)
    fin_cases a <;> fin_cases b <;> rfl

include hC in
/-- The truncated edges contain the equivalences and are closed under composition and base
change. -/
theorem isBaseChangeStable_truncatedEdges (n : ℕ) : IsBaseChangeStable (truncatedEdges C n) := by
  induction n with
  | zero => exact isGeometricSetup_core.toIsBaseChangeStable
  | succ n ih =>
    refine ⟨fun e he ↦ truncatedEdges_mono (Nat.zero_le _) ((Edge.edge_mem_core_iff e).2 he),
      fun {x y z f g h} s hf hg ↦ ?_, fun {σ} hσ h ↦ ?_⟩
    · obtain ⟨F, h₁, h₂, h₃⟩ := exists_diagram_of_compStruct s
      rw [← h₁, app_leEdge_mem_truncatedEdges_succ_iff] at hf
      rw [← h₂, app_leEdge_mem_truncatedEdges_succ_iff] at hg
      rw [← h₃, app_leEdge_mem_truncatedEdges_succ_iff]
      exact .of_diagonal hC ih F le_rfl le_rfl _ _ _ hf hg
    · obtain ⟨F, rfl⟩ := exists_diagram_of_square σ
      rw [square.edgeFst_comp_edge, edgeFst_square_one,
        app_leEdge_mem_truncatedEdges_succ_iff] at h
      rw [square.edgeFst_comp_edge, edgeFst_square_zero, app_leEdge_mem_truncatedEdges_succ_iff]
      exact .diagonal_of_isPullbackSquare hC ih F _ _ _ _ hσ h

end SSet
