/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridClass.Restricted
public import TauCeti.CategoryTheory.UpperTriangularGrid

/-!
# The nerve of upper triangular diagrams

An upper triangular diagram has an entry at each pair of indices `i ≤ j`. Its
restriction to any rectangle in the triangle must be a grid of the class. Restricting
a square grid along the inclusion of the triangle retains its diagonal and gives
a compatible family of rectangles, hence a simplex of the restricted diagonal.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial

universe u v

namespace TauCeti.GridClass

/-- Pairs of endpoints of a subinterval with the componentwise order. -/
abbrev Index (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

/-- The triangle as a subcategory of the square. -/
def inclusion (n : ℕ) : Index n ⥤ Fin (n + 1) × Fin (n + 1) where
  obj p := p.val
  map f := (homOfLE (leOfHom f).1, homOfLE (leOfHom f).2)

/-- Each bisimplex of `Cpt_n` parametrizes a rectangle inside the upper triangle. -/
def rectangle {n : SimplexCategory} {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    Fin (pq.1.unop.len + 1) × Fin (pq.2.unop.len + 1) ⥤ Index n.len where
  obj p := ⟨(x.val.down.1.toOrderHom p.1, x.val.down.2.toOrderHom p.2), x.property _ _⟩
  map f := homOfLE ⟨x.val.down.1.toOrderHom.monotone (leOfHom f.1),
    x.val.down.2.toOrderHom.monotone (leOfHom f.2)⟩

variable {C : Type u} [Category.{v} C] (G : GridClass C)

/-- Every rectangle contained in the upper triangle is a grid of the class. -/
def UpperMem {n : ℕ} (F : Index n ⥤ C) : Prop :=
  ∀ ⦃pq⦄ (x : (compactificationBisimplex.{0}.obj ⦋n⦌).obj pq),
    G.Mem (rectangle x ⋙ F)

variable (C)

/-- The simplicial set of upper triangular diagrams. -/
def upperNerve : SSet.{max u v} where
  obj n := {F : Index n.unop.len ⥤ C // G.UpperMem F}
  map θ := TypeCat.ofHom fun F =>
    ⟨UpperTriangularGrid.reindex θ.unop.toOrderHom ⋙ F.val, fun pq x ↦
      F.property ((compactificationBisimplex.map θ.unop).app pq x)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction of a square grid to the upper triangle. -/
def toUpperNerve : G.squareNerve ⟶ G.upperNerve where
  app n := TypeCat.ofHom fun F =>
    ⟨inclusion n.unop.len ⋙ F.val, fun _ x ↦
      G.prod_comp F.property x.val.down.1.toOrderHom.monotone x.val.down.2.toOrderHom.monotone⟩
  naturality _ _ _ := rfl

/-- Read off all rectangular subgrids of a triangular diagram. -/
def upperNerveToRestrictedDiagonal :
    G.upperNerve ⟶ restrictedDiagonal G.biNerve where
  app _ := TypeCat.ofHom fun F =>
    { app _ := TypeCat.ofHom fun x =>
        ⟨rectangle x ⋙ F.val, F.property ⟨⟨x.val.down⟩, x.property⟩⟩
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
theorem toUpperNerve_comp_upperNerveToRestrictedDiagonal :
    G.toUpperNerve ≫ G.upperNerveToRestrictedDiagonal =
      G.toRestrictedDiagonal := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
  rw [toRestrictedDiagonal_app_apply, ← restrictedDiagonalMap_app_apply]
  refine NatTrans.ext (funext fun pq ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  exact (squareNerveIsoDiagonal_restrictedDiagonalMap_app_app_coe F x).symm

end TauCeti.GridClass
