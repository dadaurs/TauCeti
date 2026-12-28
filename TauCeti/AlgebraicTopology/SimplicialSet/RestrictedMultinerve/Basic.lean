/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Restricted multisimplicial nerves of simplicial sets

A multisimplex is a map from a product of standard simplices to a simplicial
set. For each direction we specify a set of allowed edges, and for each
ordered pair of distinct directions a set of allowed squares. We test every
coordinate edge and rectangle, including nonconsecutive and repeated vertices.
Products are categorical products in simplicial sets. In particular the tests
see the entire coherent square, including its two triangles.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 3.16 and Theorem 5.4.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace TauCeti

namespace restrictedMultinerve

variable {I : Type} {D D' : I → SSet.{u}}

/-- A coordinate edge, constant outside direction `i`. -/
@[expose]
public def IsAxis (i : I) (e : Δ[1] ⟶ ∏ᶜ D) : Prop :=
  ∀ k, k ≠ i → ∃ x, e ≫ Pi.π D k = SSet.const x

/-- A rectangle varying in directions `i` and `j` on its first and second factors. -/
public structure IsRectangle (i j : I) (r : Δ[1] ⊗ Δ[1] ⟶ ∏ᶜ D) : Prop where
  fst : ∃ e, r ≫ Pi.π D i = CartesianMonoidalCategory.fst _ _ ≫ e
  snd : ∃ e, r ≫ Pi.π D j = CartesianMonoidalCategory.snd _ _ ≫ e
  other : ∀ k, k ≠ i → k ≠ j → ∃ x, r ≫ Pi.π D k = SSet.const x

public lemma IsAxis.map {i : I} {e : Δ[1] ⟶ ∏ᶜ D'} (h : IsAxis i e)
    (f : ∀ i, D' i ⟶ D i) : IsAxis i (e ≫ Limits.Pi.map f) := by
  intro k hk
  obtain ⟨x, hx⟩ := h k hk
  refine ⟨(f k).app _ x, ?_⟩
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, hx, SSet.const_comp]

public lemma IsRectangle.map {i j : I} {r : Δ[1] ⊗ Δ[1] ⟶ ∏ᶜ D'}
    (h : IsRectangle i j r) (f : ∀ i, D' i ⟶ D i) : IsRectangle i j (r ≫ Limits.Pi.map f) := by
  constructor
  · obtain ⟨e, he⟩ := h.fst
    exact ⟨e ≫ f i, by rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, he, Category.assoc]⟩
  · obtain ⟨e, he⟩ := h.snd
    exact ⟨e ≫ f j, by rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, he, Category.assoc]⟩
  · intro k hi hj
    obtain ⟨x, hx⟩ := h.other k hi hj
    refine ⟨(f k).app _ x, ?_⟩
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, hx, SSet.const_comp]

variable {C : SSet.{u}} (E : I → Set (C _⦋1⦌)) (T : I → I → Set (Δ[1] ⊗ Δ[1] ⟶ C))

/-- A diagram carrying coordinate edges to marked edges and coordinate
rectangles to the designated squares. -/
public structure IsGrid (F : ∏ᶜ D ⟶ C) : Prop where
  edge : ∀ i e, IsAxis i e → SSet.yonedaEquiv (e ≫ F) ∈ E i
  square : ∀ i j, i ≠ j → ∀ r, IsRectangle i j r → r ≫ F ∈ T i j

variable {E T}

public lemma IsGrid.precomp {F : ∏ᶜ D ⟶ C} (h : IsGrid E T F)
    (f : ∀ i, D' i ⟶ D i) : IsGrid E T (Limits.Pi.map f ≫ F) where
  edge i e he := by
    rw [← Category.assoc]
    exact h.edge _ _ (he.map f)
  square i j hij r hr := by
    rw [← Category.assoc]
    exact h.square _ _ hij _ (hr.map f)

/-- The factors of the grid at the tuple of degrees `n`. -/
@[expose]
public def factors (n : I → SimplexCategoryᵒᵖ) (i : I) : SSet.{u} :=
  SSet.stdSimplex.obj (n i).unop

/-- Precomposition in all directions at once. -/
@[expose]
public def operator {m n : I → SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ∏ᶜ factors.{u} n ⟶ ∏ᶜ factors.{u} m :=
  Limits.Pi.map fun i => SSet.stdSimplex.map (f i).unop

@[simp]
public lemma operator_id (m : I → SimplexCategoryᵒᵖ) :
    operator.{u} (𝟙 m) = 𝟙 _ := by
  simp only [operator, CategoryTheory.Pi.id_apply, unop_id, CategoryTheory.Functor.map_id]
  exact Limits.Pi.map_id (f := factors.{u} m)

public lemma operator_comp {m n k : I → SimplexCategoryᵒᵖ} (f : m ⟶ n) (g : n ⟶ k) :
    operator.{u} (f ≫ g) = operator g ≫ operator f := by
  simp only [operator, CategoryTheory.Pi.comp_apply, unop_comp, SSet.stdSimplex.map_comp]
  exact (Limits.Pi.map_comp_map (f := factors.{u} k) (g := factors.{u} n) (h := factors.{u} m)
    (fun i => SSet.stdSimplex.map (g i).unop) (fun i => SSet.stdSimplex.map (f i).unop)).symm

end restrictedMultinerve

open restrictedMultinerve

/-- The restricted multisimplicial nerve of a simplicial set with directional
edge and square conditions. -/
@[expose]
public def restrictedMultinerve {I : Type} {C : SSet.{u}}
    (E : I → Set (C _⦋1⦌)) (T : I → I → Set (Δ[1] ⊗ Δ[1] ⟶ C)) :
    (I → SimplexCategoryᵒᵖ) ⥤ Type u where
  obj n := { F : ∏ᶜ factors.{u} n ⟶ C // IsGrid E T F }
  map f := TypeCat.ofHom fun F => ⟨operator f ≫ F.val, F.property.precomp _⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun F => Subtype.ext ?_
    change operator (𝟙 n) ≫ F.val = F.val
    rw [operator_id, Category.id_comp]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun F => Subtype.ext ?_
    change operator (f ≫ g) ≫ F.val = operator g ≫ operator f ≫ F.val
    rw [operator_comp, Category.assoc]

end TauCeti
