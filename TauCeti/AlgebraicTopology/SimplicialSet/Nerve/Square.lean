/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cospan

/-!
# Squares in the nerve of a preorder

A square in the nerve of a preorder is determined by its four vertices, which are related in the
expected way. We define the square with given vertices and identify its edges.

## Main declarations

* `CategoryTheory.nerve.square`: the square with given vertices.
* `CategoryTheory.nerve.eq_square`: every square is of this form.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet.square

variable {C D : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ D) (φ : D ⟶ C)

lemma edgeFst_comp_edge (b : Fin 2) :
    (edgeFst (σ ≫ φ) b).edge = φ.app _ (edgeFst σ b).edge := by
  rw [edgeFst_edge, edgeFst_edge, ← Category.assoc, SSet.yonedaEquiv_comp]

lemma edgeSnd_comp_edge (a : Fin 2) :
    (edgeSnd (σ ≫ φ) a).edge = φ.app _ (edgeSnd σ a).edge := by
  rw [edgeSnd_edge, edgeSnd_edge, ← Category.assoc, SSet.yonedaEquiv_comp]

lemma vertex_comp (a b : Fin 2) : vertex (σ ≫ φ) a b = φ.app _ (vertex σ a b) := by
  rw [vertex_def, vertex_def, ← Category.assoc, SSet.yonedaEquiv_comp]

/-- Every vertex of the square is one of the four vertices `(a, b)`. -/
lemma exists_vertex_id_eq (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : ∃ a b,
    vertex (𝟙 _) a b = x := by
  obtain ⟨x, y⟩ := x
  obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  refine ⟨a, b, ?_⟩
  rw [vertex_def, Category.comp_id]
  fin_cases a <;> fin_cases b <;>
    exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

end SSet.square

namespace CategoryTheory.nerve

variable {P : Type u} [Preorder P]

/-- Squares in the nerve of a preorder agree if their vertices do. -/
lemma square_ext {s t : Δ[1] ⊗ Δ[1] ⟶ nerve P}
    (h : ∀ a b, nerveEquiv (square.vertex s a b) = nerveEquiv (square.vertex t a b)) : s = t := by
  refine hom_ext_of_preorder fun x ↦ ?_
  obtain ⟨a, b, rfl⟩ := square.exists_vertex_id_eq x
  have := h a b
  rwa [← Category.id_comp s, ← Category.id_comp t, square.vertex_comp, square.vertex_comp] at this

/-- An edge of the nerve of a preorder is given by an inequality. -/
lemma edge_eq_leEdge {x y : (nerve P) _⦋0⦌} (e : (nerve P).Edge x y) {a b : P}
    (ha : nerveEquiv x = a) (hb : nerveEquiv y = b) :
    ∃ h : a ≤ b, e.edge = (leEdge h).edge := by
  subst ha hb
  exact ⟨leOfHom (nerve.homEquiv e), edge_eq_of_eq _ _ (nerveEquiv.symm_apply_apply _).symm
    (nerveEquiv.symm_apply_apply _).symm⟩

variable {a b c d : P}

/-- The square in the nerve of a preorder with vertices `d`, `a`, `b` and `c` at `(0, 0)`,
`(1, 0)`, `(0, 1)` and `(1, 1)`. -/
noncomputable def square (hda : d ≤ a) (hdb : d ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ nerve P :=
  homOfVertex (fun x ↦ if x.1 0 = 0 then if x.2 0 = 0 then d else b
    else if x.2 0 = 0 then a else c) (by
      intro x y e
      have h₁ : x.1 0 ≤ y.1 0 := le_of_edge_stdSimplex (e.map (fst Δ[1] Δ[1]))
      have h₂ : x.2 0 ≤ y.2 0 := le_of_edge_stdSimplex (e.map (snd Δ[1] Δ[1]))
      split_ifs
      all_goals first
        | exact le_rfl | exact hda | exact hdb | exact hac | exact hbc
        | exact hda.trans hac | (exfalso; lia))

section

variable (hda : d ≤ a) (hdb : d ≤ b) (hac : a ≤ c) (hbc : b ≤ c)

@[simp]
lemma nerveEquiv_vertex_square (i j : Fin 2) :
    nerveEquiv (square.vertex (square hda hdb hac hbc) i j) = ![![d, b], ![a, c]] i j := by
  rw [← Category.id_comp (square hda hdb hac hbc), square.vertex_comp, square,
    nerveEquiv_homOfVertex_app, square.vertex_def]
  fin_cases i <;> fin_cases j <;> rfl

/-- A square with the given vertices is `square`. -/
lemma eq_square {s : Δ[1] ⊗ Δ[1] ⟶ nerve P} (h₀₀ : nerveEquiv (square.vertex s 0 0) = d)
    (h₁₀ : nerveEquiv (square.vertex s 1 0) = a) (h₀₁ : nerveEquiv (square.vertex s 0 1) = b)
    (h₁₁ : nerveEquiv (square.vertex s 1 1) = c) : s = square hda hdb hac hbc := by
  refine square_ext fun i j ↦ ?_
  rw [nerveEquiv_vertex_square]
  fin_cases i <;> fin_cases j
  exacts [h₀₀, h₀₁, h₁₀, h₁₁]

lemma edgeFst_square_zero :
    (square.edgeFst (square hda hdb hac hbc) 0).edge = (leEdge hda).edge :=
  (edge_eq_leEdge _ (nerveEquiv_vertex_square ..) (nerveEquiv_vertex_square ..)).choose_spec

lemma edgeFst_square_one :
    (square.edgeFst (square hda hdb hac hbc) 1).edge = (leEdge hbc).edge :=
  (edge_eq_leEdge _ (nerveEquiv_vertex_square ..) (nerveEquiv_vertex_square ..)).choose_spec

lemma edgeSnd_square_zero :
    (square.edgeSnd (square hda hdb hac hbc) 0).edge = (leEdge hdb).edge :=
  (edge_eq_leEdge _ (nerveEquiv_vertex_square ..) (nerveEquiv_vertex_square ..)).choose_spec

lemma edgeSnd_square_one :
    (square.edgeSnd (square hda hdb hac hbc) 1).edge = (leEdge hac).edge :=
  (edge_eq_leEdge _ (nerveEquiv_vertex_square ..) (nerveEquiv_vertex_square ..)).choose_spec

/-- Interchanging the two directions of a square. -/
lemma braiding_square : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ square hda hdb hac hbc =
    square hdb hda hbc hac :=
  eq_square _ _ _ _ (by simp) (by simp) (by simp) (by simp)

end

end CategoryTheory.nerve
