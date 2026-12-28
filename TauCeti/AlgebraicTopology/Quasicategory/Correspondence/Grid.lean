/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Correspondences given by Cartesian grids

Let `φ : A ⊗ B ⟶ C` be a map of simplicial sets which sends the edges in the direction of `A` to
edges in `E`, and the products of an edge of `A` and an edge of `B` to pullback squares. Edges of `A`
then act covariantly and edges of `B` contravariantly on correspondences: there is a map
`A ⊗ Bᵒᵖ ⟶ corr C E` (`SSet.corr.ofGrid`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {A B C : SSet.{u}} {E : Set (C _⦋1⦌)} {n m : SimplexCategory}

/-- A map `φ : A ⊗ B ⟶ C` is a grid if it sends edges in the direction of `A` to `E` and products of
edges to pullback squares. -/
structure IsGrid (E : Set (C _⦋1⦌)) (φ : A ⊗ B ⟶ C) : Prop where
  /-- The edges in the first direction are admissible. -/
  mem (a : A _⦋1⦌) (b : B _⦋0⦌) : φ.app _ (a, B.σ 0 b) ∈ E
  /-- The squares in the two directions are pullbacks. -/
  isPullbackSquare (a : A _⦋1⦌) (b : B _⦋1⦌) :
    IsPullbackSquare ((yonedaEquiv.symm a ⊗ₘ yonedaEquiv.symm b) ≫ φ)

/-- The interval diagram given by a map `φ : A ⊗ B ⟶ C` and a pair of simplices: the interval
`[i, j]` is sent to the value of `φ` at the vertex `i` of the first simplex and the vertex `j` of the
second one, in the reversed numbering. -/
def gridDiagram (φ : A ⊗ B ⟶ C) (a : A.obj (op n)) (b : B.obj (op n)) : shape.obj n ⟶ C :=
  CartesianMonoidalCategory.lift (lower n ≫ yonedaEquiv.symm a) (upper n ≫ yonedaEquiv.symm b) ≫ φ

lemma IsGrid.isSimplex {φ : A ⊗ B ⟶ C} (hφ : IsGrid E φ) (a : A.obj (op n)) (b : B.obj (op n)) :
    IsSimplex E (gridDiagram φ a b) where
  mem α j h := by
    rw [gridDiagram, comp_lift_assoc, horizontal_lower_assoc, horizontal_upper_assoc,
      yonedaEquiv_symm_naturality_left, const_comp, yonedaEquiv_comp]
    refine Set.mem_of_eq_of_mem (congrArg (φ.app _) (Prod.ext ?_ ?_)) (hφ.mem (A.map α.op a)
      ((yonedaEquiv.symm b).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n j.rev))))
    · exact yonedaEquiv.apply_symm_apply (A.map α.op a)
    · exact (σ_zero_eq_yonedaEquiv_const _).symm
  cartesian α β h := by
    have : rect α β h ≫ gridDiagram φ a b =
        (yonedaEquiv.symm (A.map α.op a) ⊗ₘ
          yonedaEquiv.symm (B.map (SimplexCategory.rev.map β).op b)) ≫ φ := by
      rw [gridDiagram, comp_lift_assoc, ← Category.assoc, rect_lower, ← Category.assoc (rect _ _ _),
        rect_upper, Category.assoc, Category.assoc, yonedaEquiv_symm_naturality_left,
        yonedaEquiv_symm_naturality_left]
      rfl
    rw [this]
    exact hφ.isPullbackSquare _ _

/-- The map to correspondences given by a grid, covariant in the first variable and contravariant in
the second. -/
def ofGrid (φ : A ⊗ B ⟶ C) (hφ : IsGrid E φ) : A ⊗ B.op ⟶ corr C E where
  app d := ↾fun x ↦ ⟨_, hφ.isSimplex (n := d.unop) x.1 (opObjEquiv x.2)⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change gridDiagram φ (A.map θ x.1) (B.map (SimplexCategory.rev.map θ.unop).op
      (opObjEquiv x.2)) = shape.map θ.unop ≫ gridDiagram φ x.1 (opObjEquiv x.2)
    rw [gridDiagram, gridDiagram, comp_lift_assoc, shape_map_lower_assoc, shape_map_upper_assoc,
      yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
    rfl

lemma ofGrid_app_val (φ : A ⊗ B ⟶ C) (hφ : IsGrid E φ) (x : (A ⊗ B.op).obj (op n)) :
    ((ofGrid φ hφ).app _ x).val = gridDiagram φ x.1 (opObjEquiv x.2) := rfl

variable [Quasicategory C]

/-- A pullback square whose edges in the first direction are admissible is a grid. -/
lemma isGrid_of_isPullbackSquare (hE : IsGeometricSetup C E) {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) (h : (square.edgeFst σ 1).edge ∈ E) : IsGrid E σ where
  mem a b := by
    obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    rcases SimplexCategory.eq_of_one_to_one a with ⟨i, rfl⟩ | rfl
    · refine Set.mem_of_eq_of_mem ?_ (hE.mem_of_isEquivalence _ (Edge.isEquivalence_id
        (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm b))))
      exact σ.naturality_apply (SimplexCategory.σ 0).op
        ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm b) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
    · have h' : ∀ b : Fin 2, (square.edgeFst σ b).edge ∈ E :=
        Fin.forall_fin_two.2 ⟨hE.mem_of_isPullbackSquare hσ h, h⟩
      refine Set.mem_of_eq_of_mem ?_ (h' b)
      rw [square.edgeFst_edge]
      rfl
  isPullbackSquare a b := by
    obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
    rcases SimplexCategory.eq_of_one_to_one a with ⟨i, rfl⟩ | rfl
    · exact square.isPullbackSquare_snd_comp (lift (const (stdSimplex.obj₀Equiv.symm i))
        (yonedaEquiv.symm (stdSimplex.objEquiv.symm b)) ≫ σ)
    rcases SimplexCategory.eq_of_one_to_one b with ⟨j, rfl⟩ | rfl
    · rw [← square.isPullbackSquare_flip_iff]
      exact square.isPullbackSquare_snd_comp (lift
        (yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 _)))
        (const (stdSimplex.obj₀Equiv.symm j)) ≫ σ)
    · have : yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 𝟙 (Δ[1] : SSet.{u}) :=
        yonedaEquiv.symm_apply_apply (𝟙 (Δ[1] : SSet.{u}))
      rw [this]
      exact Set.mem_of_eq_of_mem (s := Set.ofPred IsPullbackSquare) (Category.id_comp σ) hσ

/-- The square of correspondences given by a pullback square in `C` whose edges in the first
direction are admissible. It is covariant in the first direction, where the edges act through their
second legs, and contravariant in the second direction. -/
def mixedSquare (hE : IsGeometricSetup C E) {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (h : (square.edgeFst σ 1).edge ∈ E) : Δ[1] ⊗ Δ[1] ⟶ corr C E :=
  Δ[1] ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ ofGrid σ (isGrid_of_isPullbackSquare hE hσ h)

/-- Reversal of both directions of the square. -/
def reverseSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}).op where
  app d := ↾fun x ↦ (opObjEquiv (X := Δ[1] ⊗ Δ[1]) (n := d)).symm
    (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d x.1),
      opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d x.2))
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    have h₁ := (stdSimplex.opIso.{u} ⦋1⦌).inv.naturality_apply θ x.1
    have h₂ := (stdSimplex.opIso.{u} ⦋1⦌).inv.naturality_apply θ x.2
    exact Prod.ext h₁ h₂

/-- The square of correspondences given by a square in `C`, contravariant in both directions. -/
def contravariantSquare (hE : IsGeometricSetup C E) (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    Δ[1] ⊗ Δ[1] ⟶ corr C E :=
  reverseSquare ≫ opFunctor.map σ ≫ contravariant hE

end SSet.corr
