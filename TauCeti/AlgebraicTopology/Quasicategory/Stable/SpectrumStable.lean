/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Grid
import TauCeti.AlgebraicTopology.Quasicategory.Stable.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopCriterion

/-!
# Spectrum objects form a stable quasicategory

Let `C` be a quasicategory with a zero vertex and pullbacks. The quasicategory `Sp(C)` of spectrum
objects of `C` is stable.

By `SSet.IsStable.of_isCatEquiv_loop` it suffices that the functor taking a loop square in `Sp(C)`
to its vertex `(0, 0)` is an equivalence. Taking a loop square to its vertex `(1, 1)` is an
equivalence, since `Sp(C)` has a zero vertex and pullbacks. The proof constructs a functor `Φ` from
`Sp(C)` to the loop squares in `Sp(C)` whose value at `E` has `E` as its vertex `(0, 0)`, and has
the shift of `E` as its vertex `(1, 1)`. The shift is an equivalence, so `Φ` is one, and hence so is
looping.

For the construction of `Φ`, two consecutive loop squares of `E` extend to a grid `Δ[2] ⊗ Δ[2]`.
The map `SSet.gridMap` from `(Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1])` to `Δ[2] ⊗ Δ[2]` sends `(x, s)` to
`(max x₁ (s₁ (x₂ + 1)), max x₂ (s₂ (x₁ + 1)))`. It restricts to the first square of the grid for
`s = (0, 0)` and to the transpose of the second one for `s = (1, 1)`. For the other two vertices `s`
its values are vertices of the grid that go to zero vertices.

## Main results

* `SSet.spectrumObjects.exists_deloop`: every spectrum object is a loop object, functorially.
* `SSet.spectrumObjects.rlp_shift`: the shift of spectrum objects is a trivial fibration.
* `SSet.spectrumObjects.isStable`: `Sp(C)` is stable.

## References

* J. Lurie, *Higher Algebra*, Corollary 1.4.2.17 and Proposition 1.4.2.24.
* The library *Quantum Topology* (`github.com/formal-math-library/quantum-topology`,
  `SpectraUniversal/SpectraStable.lean`) proves this for its own definitions of limits and
  stability. The reduction to looping follows that library; the construction of `Φ` differs.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite MorphismProperty

namespace SSet

variable {C K S Z : SSet.{u}}

section Grid

/-- The component `(x, y, s) ↦ max x (s * (y + 1))` of `SSet.gridMap`. -/
private noncomputable def gridCoord {X : SSet.{u}} (x y s : X ⟶ Δ[1]) : X ⟶ Δ[2] :=
  lift x (lift s y ≫ prodStdSimplex.ofMonotone
    ⟨fun z ↦ if z.1 = 0 then 0 else z.2.succ, by decide⟩) ≫
      prodStdSimplex.ofMonotone ⟨fun z ↦ max z.1.castSucc z.2, by decide⟩

private lemma gridCoord_app_apply {X : SSet.{u}} (x y s : X ⟶ Δ[1]) {l : ℕ} (z : X _⦋l⦌)
    (i : Fin (l + 1)) : (gridCoord x y s).app _ z i =
      max (x.app _ z i).castSucc (if s.app _ z i = 0 then 0 else (y.app _ z i).succ) := by
  refine (prodStdSimplex.ofMonotone_app_apply _ _ _).trans ?_
  exact congrArg (max _) (prodStdSimplex.ofMonotone_app_apply _ _ _)

/-- The map from a square of squares to the grid. -/
private noncomputable def gridMap : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ (Δ[2] ⊗ Δ[2] : SSet.{u}) :=
  lift (gridCoord (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _))
    (gridCoord (fst _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _))

private lemma gridMap_fst {l : ℕ} (z : ((Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) _⦋l⦌)
    (i : Fin (l + 1)) : (gridMap.app _ z).1 i =
      max (z.1.1 i).castSucc (if z.2.1 i = 0 then 0 else (z.1.2 i).succ) :=
  gridCoord_app_apply _ _ _ z i

private lemma gridMap_snd {l : ℕ} (z : ((Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) _⦋l⦌)
    (i : Fin (l + 1)) : (gridMap.app _ z).2 i =
      max (z.1.2 i).castSucc (if z.2.2 i = 0 then 0 else (z.1.1 i).succ) :=
  gridCoord_app_apply _ _ _ z i

private noncomputable abbrev inner (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[2] := lift (𝟙 _) (const s) ≫ gridMap

private noncomputable abbrev outer (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[2] := lift (const x) (𝟙 _) ≫ gridMap

private lemma inner_fst (a b : Fin 2) {l : ℕ} (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋l⦌)
    (i : Fin (l + 1)) : ((inner (square.pt a b)).app _ z).1 i =
      max (z.1 i).castSucc (if a = 0 then 0 else (z.2 i).succ) :=
  gridMap_fst _ _

private lemma inner_snd (a b : Fin 2) {l : ℕ} (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋l⦌)
    (i : Fin (l + 1)) : ((inner (square.pt a b)).app _ z).2 i =
      max (z.2 i).castSucc (if b = 0 then 0 else (z.1 i).succ) :=
  gridMap_snd _ _

private lemma outer_fst (a b : Fin 2) {l : ℕ} (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋l⦌)
    (i : Fin (l + 1)) : ((outer (square.pt a b)).app _ z).1 i =
      max a.castSucc (if z.1 i = 0 then 0 else b.succ) :=
  gridMap_fst _ _

private lemma outer_snd (a b : Fin 2) {l : ℕ} (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋l⦌)
    (i : Fin (l + 1)) : ((outer (square.pt a b)).app _ z).2 i =
      max b.castSucc (if z.2 i = 0 then 0 else a.succ) :=
  gridMap_snd _ _

private lemma inner_zero : inner (square.pt.{u} 0 0) = stdSimplex.δ 2 ⊗ₘ stdSimplex.δ 2 := by
  refine prodStdSimplex.hom_ext_vertices (fun z i ↦ ?_) (fun z i ↦ ?_)
  · rw [inner_fst]
    change _ = (2 : Fin 3).succAbove (z.1 i)
    generalize z.1 i = a, z.2 i = b
    decide +revert
  · rw [inner_snd]
    change _ = (2 : Fin 3).succAbove (z.2 i)
    generalize z.1 i = a, z.2 i = b
    decide +revert

private lemma inner_one : inner (square.pt.{u} 1 1) =
    (β_ _ _).hom ≫ (stdSimplex.δ 0 ⊗ₘ stdSimplex.δ 0) := by
  refine prodStdSimplex.hom_ext_vertices (fun z i ↦ ?_) (fun z i ↦ ?_)
  · rw [inner_fst]
    change _ = (0 : Fin 3).succAbove (z.2 i)
    generalize z.1 i = a, z.2 i = b
    decide +revert
  · rw [inner_snd]
    change _ = (0 : Fin 3).succAbove (z.1 i)
    generalize z.1 i = a, z.2 i = b
    decide +revert

private lemma outer_zero : outer (square.pt.{u} 0 0) = stdSimplex.δ 2 ⊗ₘ stdSimplex.δ 2 := by
  refine prodStdSimplex.hom_ext_vertices (fun z i ↦ ?_) (fun z i ↦ ?_)
  · rw [outer_fst]
    change _ = (2 : Fin 3).succAbove (z.1 i)
    generalize z.1 i = a
    decide +revert
  · rw [outer_snd]
    change _ = (2 : Fin 3).succAbove (z.2 i)
    generalize z.2 i = b
    decide +revert

private lemma outer_one : outer (square.pt.{u} 1 1) = stdSimplex.δ 0 ⊗ₘ stdSimplex.δ 0 := by
  refine prodStdSimplex.hom_ext_vertices (fun z i ↦ ?_) (fun z i ↦ ?_)
  · rw [outer_fst]
    change _ = (0 : Fin 3).succAbove (z.1 i)
    generalize z.1 i = a
    decide +revert
  · rw [outer_snd]
    change _ = (0 : Fin 3).succAbove (z.2 i)
    generalize z.2 i = b
    decide +revert

/-- Every vertex of the square is one of the four vertices `(a, b)`. -/
private lemma exists_eq_pt (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : ∃ a b, x = square.pt a b := by
  refine ⟨x.1 0, x.2 0, Prod.ext (stdSimplex.ext _ _ fun t ↦ ?_) (stdSimplex.ext _ _ fun t ↦ ?_)⟩ <;>
    fin_cases t <;> rfl

/-- The vertex `(a, b)` of the grid. -/
private noncomputable abbrev gridPt (a b : Fin 3) : (Δ[2] ⊗ Δ[2] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.const 2 a _, stdSimplex.const 2 b _)

private lemma eq_gridPt {x : (Δ[2] ⊗ Δ[2] : SSet.{u}) _⦋0⦌} {a b : Fin 3} (h₁ : x.1 0 = a)
    (h₂ : x.2 0 = b) : x = gridPt a b := by
  subst h₁ h₂
  refine Prod.ext (stdSimplex.ext _ _ fun t ↦ ?_) (stdSimplex.ext _ _ fun t ↦ ?_) <;>
    fin_cases t <;> rfl

variable [Quasicategory C]

/-- A square of zero vertices is a loop square. -/
private lemma isLoopSq_of_forall_isZeroVertex {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : ∀ y, C.IsZeroVertex (σ.app _ y)) : IsLoopSq σ := by
  let o := σ.app _ (square.pt 0 0)
  have ho : C.IsZeroVertex o := h _
  have h₀ : ((ihom (Δ[1] ⊗ Δ[1])).obj C).IsZeroVertex ((ihomObj₀Equiv _ C).symm (const o)) :=
    isZeroVertex_of_forall_evalAt fun k ↦ by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      simpa using ho
  have h₁ : ((ihom (Δ[1] ⊗ Δ[1])).obj C).IsZeroVertex ((ihomObj₀Equiv _ C).symm σ) :=
    isZeroVertex_of_forall_evalAt fun k ↦ by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      exact h k
  obtain ⟨e⟩ := h₁.isTerminalVertex.nonempty_edge ((ihomObj₀Equiv _ C).symm (const o))
  have he := (h₀.isTerminalVertex.nonempty_invStruct h₁.isTerminalVertex e).some.isEquivalence
  have hv (a b) : C.IsZeroVertex (square.vertex σ a b) := by
    rw [square.vertex_def, yonedaEquiv_comp]
    exact h _
  refine ⟨⟨hv _ _, ?_⟩, hv _ _⟩
  have := (isPullbackSquare_iff_of_isEquivalence e he).1
    (by rw [Equiv.apply_symm_apply]; exact (isLoopSq_const ho).isPullbackSquare)
  rwa [Equiv.apply_symm_apply] at this

variable {g : Δ[2] ⊗ Δ[2] ⟶ C} (h₁ : IsLoopSq ((stdSimplex.δ 2 ⊗ₘ stdSimplex.δ 2) ≫ g))
  (h₂ : IsLoopSq ((stdSimplex.δ 0 ⊗ₘ stdSimplex.δ 0) ≫ g))

include h₁ h₂

omit [Quasicategory C] in
private lemma isZeroVertex_grid : C.IsZeroVertex (g.app _ (gridPt 0 1)) ∧
    C.IsZeroVertex (g.app _ (gridPt 1 0)) ∧ C.IsZeroVertex (g.app _ (gridPt 1 2)) ∧
      C.IsZeroVertex (g.app _ (gridPt 2 1)) := by
  have hr : ∀ a : Fin 2, a.rev.succAbove 0 = a := by decide
  have key (i j : Fin 3) (a b : Fin 2)
      (h : C.IsZeroVertex (square.vertex ((stdSimplex.δ i ⊗ₘ stdSimplex.δ j) ≫ g) a b)) :
      C.IsZeroVertex (g.app _ (gridPt (i.succAbove a) (j.succAbove b))) := by
    rw [square.vertex_def, ← Category.assoc, yonedaEquiv_comp] at h
    have e : yonedaEquiv (lift (stdSimplex.δ a.rev) (stdSimplex.δ b.rev) ≫
        (stdSimplex.δ i ⊗ₘ stdSimplex.δ j)) =
          gridPt.{u} (i.succAbove a) (j.succAbove b) := by
      refine eq_gridPt ?_ ?_
      · change i.succAbove (a.rev.succAbove 0) = _
        rw [hr]
      · change j.succAbove (b.rev.succAbove 0) = _
        rw [hr]
    rwa [e] at h
  exact ⟨key 2 2 0 1 h₁.isZeroVertex, key 2 2 1 0 h₁.isZeroVertex', key 0 0 0 1 h₂.isZeroVertex,
    key 0 0 1 0 h₂.isZeroVertex'⟩

private lemma isLoopSq_inner (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : IsLoopSq (inner s ≫ g) := by
  obtain ⟨z₁, z₂, z₃, z₄⟩ := isZeroVertex_grid h₁ h₂
  obtain ⟨a, b, rfl⟩ := exists_eq_pt s
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rwa [inner_zero]
  · refine isLoopSq_of_forall_isZeroVertex fun y ↦ ?_
    obtain ⟨c, d, rfl⟩ := exists_eq_pt y
    change C.IsZeroVertex (g.app _ ((inner (square.pt 0 1)).app _ _))
    revert c d
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
  · refine isLoopSq_of_forall_isZeroVertex fun y ↦ ?_
    obtain ⟨c, d, rfl⟩ := exists_eq_pt y
    change C.IsZeroVertex (g.app _ ((inner (square.pt 1 0)).app _ _))
    revert c d
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
    · rwa [eq_gridPt (inner_fst _ _ _ _) (inner_snd _ _ _ _)]
  · rw [inner_one, Category.assoc]
    exact h₂.flip

private lemma isLoopSq_outer (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : IsLoopSq (outer s ≫ g) := by
  obtain ⟨z₁, z₂, z₃, z₄⟩ := isZeroVertex_grid h₁ h₂
  obtain ⟨a, b, rfl⟩ := exists_eq_pt s
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rwa [outer_zero]
  · refine isLoopSq_of_forall_isZeroVertex fun y ↦ ?_
    obtain ⟨c, d, rfl⟩ := exists_eq_pt y
    change C.IsZeroVertex (g.app _ ((outer (square.pt 0 1)).app _ _))
    revert c d
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
  · refine isLoopSq_of_forall_isZeroVertex fun y ↦ ?_
    obtain ⟨c, d, rfl⟩ := exists_eq_pt y
    change C.IsZeroVertex (g.app _ ((outer (square.pt 1 0)).app _ _))
    revert c d
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
    · rwa [eq_gridPt (outer_fst _ _ _ _) (outer_snd _ _ _ _)]
  · rwa [outer_one]

end Grid

section Family

variable {W : SSet.{u}}

/-- The family of squares, parametrized by `W` and by a square, given by a family of grids. -/
private noncomputable def gridFamily (G : Δ[2] ⊗ Δ[2] ⟶ (ihom W).obj C) :
    W ⊗ (Δ[1] ⊗ Δ[1]) ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ gridMap) ≫ uncurry G)

variable (G : Δ[2] ⊗ Δ[2] ⟶ (ihom W).obj C)

private lemma whiskerLeft_lift_const {A B D : SSet.{u}} (m : A ⊗ B ⟶ D) (s : B _⦋0⦌) :
    A ◁ lift (𝟙 W) (const s) ≫
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ m) =
        (β_ _ _).hom ≫ W ◁ (lift (𝟙 A) (const s) ≫ m) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · simp [comp_lift_assoc]

private lemma lift_const_comp {A B D : SSet.{u}} (m : A ⊗ B ⟶ D) (x : A _⦋0⦌) :
    lift (const x) (𝟙 (W ⊗ B)) ≫
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ m) =
        W ◁ (lift (const x) (𝟙 B) ≫ m) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · simp [comp_lift_assoc]

private lemma lift_const_gridFamily (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 W) (const s) ≫ gridFamily G = ihomSwapEquiv _ _ _ (inner s ≫ G) := by
  rw [ihomSwapEquiv_apply, uncurry_natural_left, gridFamily, ← curry_natural_left]
  refine congrArg curry ?_
  rw [← Category.assoc, ← Category.assoc, whiskerLeft_lift_const]

private lemma gridFamily_evalAt (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    gridFamily G ≫ evalAt x C = uncurry (outer x ≫ G) := by
  rw [uncurry_natural_left, gridFamily, curry_evalAt, ← Category.assoc,
    lift_const_comp]

private lemma ihomObj₀Equiv_gridFamily_app (w : W _⦋0⦌) (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    ihomObj₀Equiv _ C ((gridFamily G).app _ (w, s)) = inner s ≫ G ≫ evalAt w C := by
  rw [← Category.assoc, ← ihomObj₀Equiv_ihomSwapEquiv_app, ← lift_const_gridFamily]
  refine congrArg _ (congrArg ((gridFamily G).app _) (Prod.ext rfl ?_))
  change s = (const s : W ⟶ _).app _ w
  simp

private lemma lift_uncurry_evalAt {Y : SSet.{u}} (h : Y ⟶ (ihom W).obj C) (w : W _⦋0⦌) :
    lift (const w) (𝟙 _) ≫ uncurry h = h ≫ evalAt w C := by
  rw [← curry_evalAt, curry_uncurry]

end Family

namespace spectrumObjects

variable [Quasicategory C]

/-- **Every spectrum object is a loop object**, functorially: there is a functor from `Sp(C)` to
the loop squares in `Sp(C)` whose value at `E` has the vertex `(0, 0)` equal to `E`. Its vertex
`(1, 1)` is the shift of `E`. -/
theorem exists_deloop : ∃ Φ : (spectrumObjects C : SSet) ⟶
    (loopSquares (spectrumObjects C : SSet) : SSet),
      Φ ≫ loopSquares.loop _ = 𝟙 _ ∧ Φ ≫ loopSquares.base _ = shift C := by
  let W : SSet.{u} := spectrumObjects C
  let u (n : ℕ) : W ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C :=
    (spectrumObjects C).ι ≫ (pre (staircase.square n)).app C
  let τ (n : ℕ) : Δ[1] ⊗ Δ[1] ⟶ (ihom W).obj C := ihomSwapEquiv _ _ _ (u n)
  have hτ (n) (w : W _⦋0⦌) : IsLoopSq (τ n ≫ evalAt w C) := by
    rw [ihomSwapEquiv_evalAt, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ihomObj₀Equiv_pre_app_app]
    exact (mem_iff _).1 w.property n
  have hτ' (n) : (τ n).app _ (square.pt 1 1) = (τ (n + 1)).app _ (square.pt 0 0) := by
    apply (ihomObj₀Equiv _ _).injective
    rw [ihomObj₀Equiv_ihomSwapEquiv_app, ihomObj₀Equiv_ihomSwapEquiv_app, Category.assoc,
      Category.assoc, pre_app_comp_evalAt, pre_app_comp_evalAt, staircase.square_app_one_one]
  choose G hG₁ hG₂ using fun n ↦ exists_grid (hτ' n)
  have hG (n) (w : W _⦋0⦌) : IsLoopSq ((stdSimplex.δ 2 ⊗ₘ stdSimplex.δ 2) ≫ G n ≫ evalAt w C) ∧
      IsLoopSq ((stdSimplex.δ 0 ⊗ₘ stdSimplex.δ 0) ≫ G n ≫ evalAt w C) := by
    rw [reassoc_of% hG₁, reassoc_of% hG₂]
    exact ⟨hτ n w, hτ _ w⟩
  -- The family of diagrams on the staircase.
  let U : W ⊗ (Δ[1] ⊗ Δ[1]) ⟶ (ihom staircase.{u}).obj C :=
    staircase.lift (fun n ↦ gridFamily (G n)) fun n ↦ by
      rw [gridFamily_evalAt, gridFamily_evalAt, outer_one, outer_zero, hG₁, hG₂]
  have hU (n) : U ≫ (pre (staircase.square n)).app C = gridFamily (G n) :=
    staircase.lift_pre _ _ _
  let V : W ⊗ (Δ[1] ⊗ Δ[1]) ⟶ (spectrumObjects C : SSet) := lift U fun z n ↦ by
    rw [← ihomObj₀Equiv_pre_app_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hU]
    rw [show z = (z.1, z.2) from rfl, ihomObj₀Equiv_gridFamily_app]
    exact isLoopSq_inner (hG n _).1 (hG n _).2 _
  have hV : V ≫ (spectrumObjects C).ι = U := lift_ι _ _
  have key (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (n : ℕ) :
      (CartesianMonoidalCategory.lift (𝟙 W) (const s) ≫ V) ≫
        (spectrumObjects C).ι ≫ (pre (staircase.square n)).app C =
          ihomSwapEquiv _ _ _ (inner s ≫ G n) := by
    rw [Category.assoc, reassoc_of% hV, hU, lift_const_gridFamily]
  have hev (s : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : ihomSwapEquiv _ _ _ (curry V) ≫ evalAt s _ =
      CartesianMonoidalCategory.lift (𝟙 W) (const s) ≫ V := by
    rw [ihomSwapEquiv_evalAt, ihomObj₀Equiv_app, uncurry_curry]
  let Φ : W ⟶ (loopSquares (spectrumObjects C : SSet) : SSet) :=
    loopSquares.lift (ihomSwapEquiv _ _ _ (curry V)) fun w ↦ by
      rw [ihomObj₀Equiv_ihomSwapEquiv_app, curry_evalAt]
      refine isLoopSq_of_comp_ι (.of_forall_evalAt fun k ↦ ?_)
      obtain ⟨n, x, rfl⟩ := staircase.exists_square_app_eq k
      rw [← pre_app_comp_evalAt, Category.assoc, Category.assoc, reassoc_of% hV, reassoc_of% hU,
        gridFamily_evalAt, lift_uncurry_evalAt, Category.assoc]
      exact isLoopSq_outer (hG n _).1 (hG n _).2 _
  refine ⟨Φ, hom_ext fun n ↦ ?_, hom_ext fun n ↦ ?_⟩
  · rw [loopSquares.loop_def, loopSquares.lift_ι_assoc, hev, key, inner_zero, hG₁,
      ← ihomSwapEquiv_symm, Equiv.symm_apply_apply, Category.id_comp]
  · rw [loopSquares.base_def, loopSquares.lift_ι_assoc, hev, key, inner_one, Category.assoc, hG₂,
      shift_ι_assoc]
    apply (ihomSwapEquiv _ _ _).injective
    rw [← ihomSwapEquiv_symm, Equiv.symm_apply_apply, ihomSwapEquiv_symm, ← Category.assoc,
      ihomSwapEquiv_comp_pre_app, ihomSwapEquiv_comp_pre_app, staircase.square_shift_assoc]
    exact congrArg (_ ≫ ·) (ihomSwapEquiv_comp_pre_app _ _)

/-- **Spectrum objects can be delooped**: if `C` has a zero vertex and pullbacks, then forgetting
the first loop square of a spectrum object is a trivial fibration. -/
theorem rlp_shift (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c) :
    (monomorphisms SSet.{u}).rlp (shift C) := by
  intro A Z i (_ : Mono i)
  refine ⟨fun {t b} sq ↦ ?_⟩
  let ρ : (ihom (Δ[1] ⊗ Δ[1])).obj C ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C := (pre (β_ _ _).hom).app C
  have hρρ : ρ ≫ ρ = 𝟙 _ := by
    apply (ihomSwapEquiv _ _ _).injective
    rw [ihomSwapEquiv_comp_pre_app, ← Category.id_comp ρ, ihomSwapEquiv_comp_pre_app,
      SymmetricCategory.symmetry_assoc]
  let u (n : ℕ) : (spectrumObjects C : SSet) ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C :=
    (spectrumObjects C).ι ≫ (pre (staircase.square n)).app C
  have hu (n) : shift C ≫ u n = u (n + 1) ≫ ρ := by
    apply (ihomSwapEquiv _ _ _).injective
    simp only [u, ρ]
    rw [shift_ι_assoc, ← Category.assoc]
    simp only [ihomSwapEquiv_comp_pre_app]
    rw [staircase.square_shift_assoc]
  have huv (n) : u n ≫ evalAt (square.pt 1 1) C = u (n + 1) ≫ evalAt (square.pt 0 0) C := by
    simp only [u, Category.assoc]
    rw [pre_app_comp_evalAt, pre_app_comp_evalAt, staircase.square_app_one_one]
  have hρv (a : Fin 2) : ρ ≫ evalAt (square.pt a a) C = evalAt (square.pt a a) C := by
    rw [pre_app_comp_evalAt]
    rfl
  have hu' (n) (z) : IsLoopSq (ihomObj₀Equiv _ C ((u n).app _ z)) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ihomObj₀Equiv_pre_app_app]
    exact (mem_iff _).1 z.property n
  -- The first square is an extension with prescribed vertex `(1, 1)`.
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_extension_of_isLoopSq i h₀ hC (t ≫ u 0)
    (b ≫ u 0 ≫ evalAt (square.pt 0 0) C) (by
      have h : u 0 ≫ evalAt (square.pt 1 1) C = shift C ≫ u 0 ≫ evalAt (square.pt 0 0) C := by
        rw [reassoc_of% hu, hρv, huv]
      rw [Category.assoc, h, reassoc_of% sq.w])
    fun a ↦ hu' 0 (t.app _ a)
  let v (n : ℕ) : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C := n.casesOn l fun n ↦ b ≫ u n ≫ ρ
  let L : Z ⟶ (ihom staircase.{u}).obj C := staircase.lift v fun n ↦ by
    cases n with
    | zero =>
      change l ≫ _ = (b ≫ u 0 ≫ ρ) ≫ _
      rw [Category.assoc, Category.assoc, hρv]
      exact hl₂
    | succ n =>
      change (b ≫ u n ≫ ρ) ≫ _ = (b ≫ u (n + 1) ≫ ρ) ≫ _
      have h (m) : (b ≫ u m ≫ ρ) ≫ evalAt (square.pt 0 0) C = b ≫ u m ≫ evalAt _ C :=
        congrArg (fun k ↦ b ≫ u m ≫ k) (hρv 0)
      have h' (m) : (b ≫ u m ≫ ρ) ≫ evalAt (square.pt 1 1) C = b ≫ u m ≫ evalAt _ C :=
        congrArg (fun k ↦ b ≫ u m ≫ k) (hρv 1)
      rw [h, h', huv]
  have hL (n) : L ≫ (pre (staircase.square n)).app C = v n := staircase.lift_pre _ _ _
  let M : Z ⟶ (spectrumObjects C : SSet) := lift L fun z n ↦ by
    rw [← ihomObj₀Equiv_pre_app_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hL]
    cases n with
    | zero => exact hl₃ z
    | succ n =>
      change IsLoopSq (ihomObj₀Equiv _ C (ρ.app _ ((u n).app _ (b.app _ z))))
      rw [ihomObj₀Equiv_pre_app_app]
      exact (hu' n _).flip
  have hM (n) : M ≫ u n = v n := by
    rw [← hL, ← Category.assoc, lift_ι]
  refine ⟨⟨⟨M, hom_ext fun n ↦ ?_, hom_ext fun n ↦ ?_⟩⟩⟩
  · change (i ≫ M) ≫ u n = t ≫ u n
    rw [Category.assoc, hM]
    cases n with
    | zero => exact hl₁
    | succ n =>
      change i ≫ b ≫ u n ≫ ρ = _
      rw [← reassoc_of% sq.w, reassoc_of% hu, hρρ, Category.comp_id]
  · change (M ≫ shift C) ≫ u n = b ≫ u n
    rw [Category.assoc, hu, reassoc_of% hM]
    change (b ≫ u n ≫ ρ) ≫ ρ = _
    rw [Category.assoc, Category.assoc, hρρ, Category.comp_id]

/-- `Sp(C)` has pullbacks if `C` has a zero vertex and pullbacks. -/
private lemma isCatEquiv_loop (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c) :
    IsCatEquiv (loopSquares.loop (spectrumObjects C : SSet)) := by
  obtain ⟨Φ, h₁, h₂⟩ := exists_deloop (C := C)
  have hb := IsCatEquiv.of_rlp (loopSquares.rlp_base (C := (spectrumObjects C : SSet))
    (hasZeroVertex h₀) (exists_isLimit h₀ hC))
  have hΦ : IsCatEquiv Φ := hb.of_comp_right (by rw [h₂]; exact .of_rlp (rlp_shift h₀ hC))
  exact hΦ.of_comp_left (by rw [h₁]; exact .id _)

/-- **Spectrum objects form a stable quasicategory** (HA Corollary 1.4.2.17): if `C` is a
quasicategory with a zero vertex and pullbacks, then `Sp(C)` is stable. -/
theorem isStable (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c) :
    (spectrumObjects C : SSet).IsStable :=
  .of_isCatEquiv_loop (hasZeroVertex h₀) (exists_isLimit h₀ hC) (isCatEquiv_loop h₀ hC)

end spectrumObjects

end SSet
