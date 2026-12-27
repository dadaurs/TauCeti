/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CommutingGrid

/-!
# Classes of grids and their nerves

A class of grids in a category `C` is a property of functors `[p] × [q] ⥤ C` which is stable
under reindexing along pairs of monotone maps. Its square members form a simplicial set
`TauCeti.GridClass.squareNerve`, a simplicial operator acting on both coordinates at once, and
restriction to the diagonal is a map to the ordinary nerve. For the class of cartesian grids and
the class of marked commuting grids this recovers `TauCeti.cartesianNerve` and
`TauCeti.commutingGridNerve`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Introduction and Section 4.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace TauCeti

/-- A property of grids in `C` stable under reindexing of both coordinates. -/
structure GridClass (C : Type u) [Category.{v} C] where
  /-- The grids in the class. -/
  Mem : ∀ {p q : ℕ}, (Fin (p + 1) × Fin (q + 1) ⥤ C) → Prop
  prod_comp : ∀ {p q p' q' : ℕ} {F : Fin (p + 1) × Fin (q + 1) ⥤ C}, Mem F →
    ∀ {f : Fin (p' + 1) → Fin (p + 1)} {g : Fin (q' + 1) → Fin (q + 1)}
      (hf : Monotone f) (hg : Monotone g), Mem (hf.functor.prod hg.functor ⋙ F)

namespace GridClass

variable {C : Type u} [Category.{v} C]

/-- The class of cartesian grids. -/
def cartesian (E₁ E₂ : MorphismProperty C) : GridClass C where
  Mem := IsCartesianGrid E₁ E₂
  prod_comp h := h.prod_comp

/-- The class of marked commuting grids. -/
def marked (E₁ E₂ : MorphismProperty C) : GridClass C where
  Mem := IsMarkedGrid E₁ E₂
  prod_comp h := h.prod_comp

variable (G : GridClass C)

/-- The simplicial set of square grids in the class. -/
def squareNerve : SSet.{max u v} where
  obj n := {F : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) ⥤ C // G.Mem F}
  map θ := TypeCat.ofHom fun F ↦
    ⟨θ.unop.toOrderHom.monotone.functor.prod θ.unop.toOrderHom.monotone.functor ⋙ F.val,
      G.prod_comp F.property θ.unop.toOrderHom.monotone θ.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restrict a square grid to its diagonal. -/
def squareNerveToNerve : G.squareNerve ⟶ nerve C where
  app _ := TypeCat.ofHom fun F ↦ Functor.diag _ ⋙ F.val
  naturality _ _ _ := rfl

variable {G} in
lemma squareNerveToNerve_app_apply {n : SimplexCategoryᵒᵖ} (F : G.squareNerve.obj n) :
    G.squareNerveToNerve.app n F = Functor.diag _ ⋙ F.val := rfl

lemma squareNerve_cartesian (E₁ E₂ : MorphismProperty C) :
    (cartesian E₁ E₂).squareNerve = cartesianNerve C E₁ E₂ := rfl

lemma squareNerve_marked (E₁ E₂ : MorphismProperty C) :
    (marked E₁ E₂).squareNerve = commutingGridNerve C E₁ E₂ := rfl

end GridClass

end TauCeti
