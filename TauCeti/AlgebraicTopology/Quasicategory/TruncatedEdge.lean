/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ComparisonComposition

/-!
# Truncated edges

Let `C` be a quasicategory with pullbacks. An edge of `C` is `(-2)`-truncated if it is an
equivalence, and it is `(n + 1)`-truncated if its diagonal is `n`-truncated. We show that the
`n`-truncated edges contain the equivalences and are closed under composition and base change.

## Main declarations

* `SSet.truncatedEdges`: the classes of truncated edges.
* `SSet.isBaseChangeStable_truncatedEdges`: closure under composition and base change.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.6.15.
* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CategoryTheory.nerve

namespace SSet

variable {C : SSet.{u}} [Quasicategory C]
  (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
  {P : Type u} [PartialOrder P] (F : nerve P ⟶ C)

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
/-- The edges whose diagonal belongs to a class which contains the equivalences and is closed under
composition and base change are closed under composition. -/
lemma hasComparisonIn_diagonal_of_compStruct {E : Set (C _⦋1⦌)} (hE : IsBaseChangeStable E)
    {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (s : Edge.CompStruct f g h)
    (hf : HasComparisonIn E (square.diagonal (SSet.yonedaEquiv.symm f.edge)))
    (hg : HasComparisonIn E (square.diagonal (SSet.yonedaEquiv.symm g.edge))) :
    HasComparisonIn E (square.diagonal (SSet.yonedaEquiv.symm h.edge)) := by
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_diagram_of_compStruct s
  rw [← h₁, square_diagonal_eq] at hf
  rw [← h₂, square_diagonal_eq] at hg
  rw [← h₃, square_diagonal_eq]
  exact .of_diagonal hC hE F le_rfl le_rfl _ _ _ hf hg

include hC in
/-- The truncated edges contain the equivalences and are closed under composition and base
change. -/
theorem isBaseChangeStable_truncatedEdges (n : ℕ) : IsBaseChangeStable (truncatedEdges C n) := by
  induction n with
  | zero => exact isGeometricSetup_core.toIsBaseChangeStable
  | succ n ih =>
    refine ⟨fun e he ↦ truncatedEdges_mono (Nat.zero_le _) ((Edge.edge_mem_core_iff e).2 he),
      fun {x y z f g h} s hf hg ↦ ?_, fun {σ} hσ h ↦ ?_⟩
    · exact hasComparisonIn_diagonal_of_compStruct hC ih s hf hg
    · obtain ⟨F, rfl⟩ := exists_diagram_of_square σ
      rw [square.edgeFst_comp_edge, edgeFst_square_one,
        app_leEdge_mem_truncatedEdges_succ_iff] at h
      rw [square.edgeFst_comp_edge, edgeFst_square_zero, app_leEdge_mem_truncatedEdges_succ_iff]
      exact .diagonal_of_isPullbackSquare hC ih F _ _ _ _ hσ h

end SSet
