/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Cells
public import Mathlib.CategoryTheory.Presentable.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalPresentable
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CardinalPresentable

/-!
# The cardinality of the category of cells

Let `κ` be an uncountable regular cardinal, and let `T` be a family of fewer than `κ` simplicial
sets. There are fewer than `κ` cells for the simplicial sets with marked maps, and fewer than `κ`
morphisms from a cell to a `κ`-presentable object. In general, the simplices of the nerve of a
category with vertices in a set of fewer than `κ` objects are fewer than `κ`, if there are fewer
than `κ` morphisms between any two of these objects.

## Main results

* `CategoryTheory.nerve.hasCardinalLT_simplices`, `CategoryTheory.nerve.small_simplices`: the
  cardinality of the nerve.
* `SSet.ShapeMarked.hasCardinalLT_cells`, `SSet.ShapeMarked.cells.hasCardinalLT_hom`: the
  cardinality of the category of cells.
-/

public section

open CategoryTheory Simplicial Opposite

universe w v u

namespace CategoryTheory.nerve

variable {κ : Cardinal.{w}}

private lemma hasCardinalLT_fin_fun (hκ : Cardinal.aleph0 ≤ κ) {X : Type u}
    (hX : HasCardinalLT X κ) (n : ℕ) : HasCardinalLT (Fin n → X) κ := by
  induction n with
  | zero => exact hasCardinalLT_of_finite _ κ hκ
  | succ n hn =>
    exact (hasCardinalLT_prod hκ hX hn).of_injective (Fin.consEquiv fun _ ↦ X).symm
      (Equiv.injective _)

/-- A simplex of the nerve is determined by the maps between its vertices. -/
private lemma exists_injective_simplices {C : Type u} [Category.{v} C] (P : C → Prop) (n : ℕ) :
    ∃ f : {F : ComposableArrows C n // ∀ i, P (F.obj i)} → (Fin (n + 1) → Fin (n + 1) →
      (Σ c : {c // P c}, Σ d : {d // P d}, (c.val ⟶ d.val))), Function.Injective f := by
  refine ⟨fun F i j ↦ ⟨⟨_, F.property i⟩, ⟨_, F.property (max i j)⟩,
    F.val.map (homOfLE (le_max_left i j))⟩, ?_⟩
  rintro ⟨F, hF⟩ ⟨G, hG⟩ h
  have h' (i j) : Arrow.mk (F.map (homOfLE (le_max_left i j))) =
      Arrow.mk (G.map (homOfLE (le_max_left i j))) :=
    congrArg (fun x : (Σ c : {c // P c}, Σ d : {d // P d}, (c.val ⟶ d.val)) ↦ Arrow.mk x.2.2)
      (congrFun (congrFun h i) j)
  refine Subtype.ext (CategoryTheory.Functor.hext
    (fun i ↦ congrArg (·.left) (h' i i)) fun i j f ↦ ?_)
  have key : ∀ k (hk : i ≤ k), k = max i j → HEq (F.map (homOfLE hk)) (G.map (homOfLE hk)) := by
    rintro _ hk rfl
    exact congr_arg_heq (fun x : Arrow C ↦ x.hom) (h' i j)
  exact key j (leOfHom f) (max_eq_right (leOfHom f)).symm

/-- The simplices of a fixed dimension of the nerve of a category, with vertices in a set of fewer
than `κ` objects, are fewer than `κ`, if there are fewer than `κ` morphisms between these
objects. -/
theorem hasCardinalLT_simplices [Fact κ.IsRegular] {C : Type u} [Category.{v} C] (P : C → Prop)
    (hP : HasCardinalLT {c // P c} κ) (hP' : ∀ c d, P c → P d → HasCardinalLT (c ⟶ d) κ) (n : ℕ) :
    HasCardinalLT {F : ComposableArrows C n // ∀ i, P (F.obj i)} κ := by
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have hA : HasCardinalLT (Σ c : {c // P c}, Σ d : {d // P d}, (c.val ⟶ d.val)) κ :=
    hasCardinalLT_sigma _ κ hP fun c ↦ hasCardinalLT_sigma _ κ hP fun d ↦
      hP' _ _ c.property d.property
  obtain ⟨f, hf⟩ := exists_injective_simplices P n
  exact (hasCardinalLT_fin_fun hκ (hasCardinalLT_fin_fun hκ hA (n + 1)) (n + 1)).of_injective f hf

/-- The simplices of a fixed dimension of the nerve of a category, with vertices in a small set of
objects, form a small set, if the morphisms between these objects do. -/
theorem small_simplices {C : Type u} [Category.{v} C] (P : C → Prop) [Small.{w} {c // P c}]
    (hP' : ∀ c d, P c → P d → Small.{w} (c ⟶ d)) (n : ℕ) :
    Small.{w} {F : ComposableArrows C n // ∀ i, P (F.obj i)} := by
  have (c : {c // P c}) (d : {c // P c}) := hP' _ _ c.property d.property
  obtain ⟨f, hf⟩ := exists_injective_simplices P n
  exact small_of_injective hf

end CategoryTheory.nerve

namespace SSet.ShapeMarked

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {T : ι → SSet.{w}}

omit [Fact κ.IsRegular] in
/-- There are fewer than `κ` cells. -/
theorem hasCardinalLT_cells (hκ : Cardinal.aleph0 < κ) (hι : HasCardinalLT ι κ) :
    HasCardinalLT {a // cells T a} κ := by
  have hN : HasCardinalLT ℕ κ := by
    rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{0, w},
      Cardinal.lift_lt]
    exact hκ
  refine ((hasCardinalLT_sum_iff _ _ κ hκ.le).2 ⟨hN, hι⟩).of_surjective
    (Sum.elim (fun n ↦ ⟨_, .stdSimplex n⟩) fun i ↦ ⟨_, .shape i⟩) ?_
  rintro ⟨_, ⟨n⟩ | ⟨i⟩⟩
  exacts [⟨.inl n, rfl⟩, ⟨.inr i, rfl⟩]

/-- There are fewer than `κ` morphisms from a cell to a `κ`-presentable object. -/
theorem cells.hasCardinalLT_hom (hκ : Cardinal.aleph0 < κ) {a : ShapeMarked T} (ha : cells T a)
    (M : ShapeMarked T)
    [∀ i, IsCardinalPresentable (T i) κ] [IsCardinalPresentable M κ] : HasCardinalLT (a ⟶ M) κ := by
  obtain ⟨h₁, h₂⟩ := (ShapeMarked.isCardinalPresentable_iff hκ M).1 ‹_›
  obtain ⟨n⟩ | ⟨i⟩ := ha
  · exact (((hasCardinalLT_N_iff hκ _).1 h₁).of_injective (Sigma.mk (β := fun n ↦ M.right _⦋n⦌) n)
      sigma_mk_injective).of_injective _ ((coyonedaStdSimplexIso n).app M).toEquiv.injective
  · exact (h₂.of_injective (Sigma.mk (β := M.Label) i) sigma_mk_injective).of_injective _
      ((coyonedaShapeIso i).app M).toEquiv.injective

end SSet.ShapeMarked
