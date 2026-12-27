/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Gluing
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CompactificationPresheaf
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridClass.UpperEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition

/-!
# Marked commuting grids and the ordinary nerve have the same diagrams

Let `C` be a category with pullbacks and let `E₁`, `E₂` be classes of morphisms such that every
morphism of `C` is a morphism of `E₂` followed by one of `E₁`. Under the usual closure
properties, restriction of a marked commuting grid to its diagonal induces equivalences of
homotopy categories of diagrams in every quasicategory.

By the comparison of a bisimplicial set with its restricted diagonal, the square grids can be
replaced by the upper triangular ones. A chain in `C` is the diagonal of the upper triangular
grids given by its compactifications, which form a weakly contractible category. A chain of
compactifications together with a chain of indices of the same length determines an upper
triangular grid, whose vertical maps combine those of the compactifications with the
comparisons between them.

## Main declarations

* `TauCeti.compactificationInterpolation`: the interpolating grids.
* `TauCeti.commutingGridNerveToNerve_isEquivalence_hoFunctor`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet Limits MorphismProperty

universe u v

namespace TauCeti

noncomputable section

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}

open GridClass

/-- Evaluate a chain of compactifications along a chain of indices, on the upper triangle. -/
@[expose]
def compactificationGrid {m n : ℕ} {F : ComposableArrows C n}
    (A : Fin (m + 1) ⥤ IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1)) :
    Index m ⥤ C :=
  ((inclusion m ⋙ CategoryTheory.Prod.fst _ _).prod' (UpperTriangularGrid.reindex a)) ⋙
    Functor.uncurry.obj (A ⋙ IntervalCompactification.forget E₂ E₁ F)

lemma compactificationGrid_map {m n : ℕ} {F : ComposableArrows C n}
    (A : Fin (m + 1) ⥤ IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1))
    {p q : Index m} (f : p ⟶ q) : (compactificationGrid A a).map f =
      (A.map (homOfLE (leOfHom f).1)).val.app ((UpperTriangularGrid.reindex a).obj p) ≫
        (A.obj q.val.1).diagram.map ((UpperTriangularGrid.reindex a).map f) := rfl

variable [E₁.HasOfPostcompProperty E₁] [E₁.IsStableUnderComposition]

/-- The evaluated grid is marked on every rectangle in the triangle. -/
lemma upperMem_compactificationGrid {m n : ℕ} {F : ComposableArrows C n}
    (A : Fin (m + 1) ⥤ IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1)) :
    (GridClass.marked E₁ E₂).UpperMem (compactificationGrid A a) := by
  refine fun pq x ↦ ⟨fun i i' hi j ↦ ?_, fun i j j' hj ↦ ?_⟩
  · rw [Functor.comp_map, compactificationGrid_map]
    exact E₁.comp_mem _ _ (IntervalCompactification.comparison_mem E₂ E₁ F _ _)
      (IntervalCompactification.vert _ _ rfl)
  · rw [Functor.comp_map, compactificationGrid_map]
    have e : A.map (homOfLE (leOfHom ((rectangle x).map
        ((𝟙 i, homOfLE hj) : ((i, j) : Fin _ × Fin _) ⟶ (i, j')))).1) = 𝟙 _ := A.map_id _
    erw [e, Category.id_comp]
    exact IntervalCompactification.horiz _ _ rfl

variable (E₁ E₂) in
/-- The family of upper triangular grids over a chain. -/
@[expose]
def compactificationGrids (x : (nerve C).Elements) :
    stdSimplex.obj x.obj.unop ⊗ (IntervalCompactification.presheaf E₂ E₁).obj x ⟶
      (GridClass.marked E₁ E₂).upperNerve where
  app _ := TypeCat.ofHom fun z ↦
    ⟨compactificationGrid (F := IntervalCompactification.chain x) z.2 z.1.down.toOrderHom,
      upperMem_compactificationGrid _ _⟩
  naturality _ _ _ := rfl

end

end TauCeti
