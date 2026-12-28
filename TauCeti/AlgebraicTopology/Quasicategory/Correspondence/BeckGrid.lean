/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Functors

/-!
# Coherent Beck–Chevalley diagrams

Given a diagram on a product of simplicial sets, suppose every edge in
the first variable is admissible and every mixed rectangle is Cartesian.
There is a canonical diagram of correspondences, covariant in the first
variable and contravariant in the second. On a chain of intervals we
evaluate the first coordinate at the lower endpoints and the second
coordinate at the upper endpoints. This supplies compatibility with all
simplicial operators at once.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {C D X Y X' Y' : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)}
  {s : X ⊗ Y ⟶ C} {n : SimplexCategory}

/-- A grid has admissible first-coordinate edges and Cartesian mixed rectangles. -/
structure IsGrid (E : Set (C _⦋1⦌)) (s : X ⊗ Y ⟶ C) : Prop where
  mem (x : Δ[1] ⟶ X) (y : Y _⦋0⦌) : yonedaEquiv (lift x (const y) ≫ s) ∈ E
  cartesian (x : Δ[1] ⟶ X) (y : Δ[1] ⟶ Y) :
    IsPullbackSquare (lift (fst _ _ ≫ x) (snd _ _ ≫ y) ≫ s)

namespace IsGrid

lemma precomp (h : IsGrid E s) (f : X' ⟶ X) (g : Y' ⟶ Y) :
    IsGrid E ((f ⊗ₘ g) ≫ s) where
  mem x y := by
    rw [lift_map_assoc, const_comp]
    exact h.mem _ _
  cartesian x y := by
    rw [lift_map_assoc, Category.assoc, Category.assoc]
    exact h.cartesian _ _

lemma postcomp (h : IsGrid E s) {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    IsGrid F (s ≫ f) where
  mem x y := by
    rw [← Category.assoc, yonedaEquiv_comp]
    exact hf.mapsTo (h.mem x y)
  cartesian x y := by
    rw [← Category.assoc]
    apply hf.isPullbackSquare (h.cartesian x y)
    rw [square.edgeFst_edge, comp_lift_assoc, lift_fst_assoc, Category.id_comp,
      lift_snd_assoc, const_comp]
    exact h.mem _ _

/-- The interval diagram on a pair of simplices. -/
lemma isSimplex (h : IsGrid E s) (x : X.obj (op n)) (y : Y.obj (op n)) :
    IsSimplex E (lift (lower n ≫ yonedaEquiv.symm x)
      (upper n ≫ yonedaEquiv.symm y) ≫ s) where
  mem a j ha := by
    rw [comp_lift_assoc, horizontal_lower_assoc, horizontal_upper_assoc, const_comp]
    exact h.mem _ _
  cartesian a b hab := by
    rw [comp_lift_assoc, ← Category.assoc, rect_lower, Category.assoc,
      ← Category.assoc (rect a b hab), rect_upper, Category.assoc]
    exact h.cartesian _ _

/-- The coherent Beck–Chevalley diagram, reversing the second coordinate. -/
def transfer (h : IsGrid E s) : X ⊗ Y.op ⟶ corr C E where
  app d := ↾fun z ↦ ⟨_, h.isSimplex (n := d.unop) z.1 (opObjEquiv z.2)⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    change lift (lower _ ≫ yonedaEquiv.symm (X.map θ z.1))
      (upper _ ≫ yonedaEquiv.symm (Y.map (SimplexCategory.rev.map θ.unop).op
        (opObjEquiv z.2))) ≫ s =
      shape.map θ.unop ≫ lift (lower _ ≫ yonedaEquiv.symm z.1)
        (upper _ ≫ yonedaEquiv.symm (opObjEquiv z.2)) ≫ s
    rw [comp_lift_assoc, shape_map_lower_assoc, shape_map_upper_assoc,
      yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
    rfl

lemma transfer_app (h : IsGrid E s) (x : X.obj (op n)) (y : Y.op.obj (op n)) :
    (h.transfer.app _ (x, y)).val = lift (lower n ≫ yonedaEquiv.symm x)
      (upper n ≫ yonedaEquiv.symm (opObjEquiv y)) ≫ s := rfl

lemma transfer_precomp (h : IsGrid E s) (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (h.precomp f g).transfer = (f ⊗ₘ opFunctor.map g) ≫ h.transfer := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  change lift (lower d.unop ≫ yonedaEquiv.symm z.1)
    (upper _ ≫ yonedaEquiv.symm (opObjEquiv z.2)) ≫ (f ⊗ₘ g) ≫ s =
    lift (lower _ ≫ yonedaEquiv.symm (f.app _ z.1))
      (upper _ ≫ yonedaEquiv.symm (g.app _ (opObjEquiv z.2))) ≫ s
  rw [lift_map_assoc, Category.assoc, Category.assoc, yonedaEquiv_symm_comp,
    yonedaEquiv_symm_comp]

lemma transfer_postcomp (h : IsGrid E s) {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    (h.postcomp hf).transfer = h.transfer ≫ map hf := rfl

/-- The row at a fixed second coordinate lands in the wide subcategory. -/
def row (h : IsGrid E s) (y : Y _⦋0⦌) : X ⟶ (wideSubcategory C E : SSet) :=
  Subcomplex.lift (lift (𝟙 X) (const y) ≫ s)
    ((range_le_wideSubcategory_iff _).2 fun x ↦ by
      have hx := h.mem (yonedaEquiv.symm x) y
      rw [← Category.comp_id (yonedaEquiv.symm x),
        ← comp_const (yonedaEquiv.symm x) y, ← comp_lift_assoc, yonedaEquiv_comp,
        Equiv.apply_symm_apply] at hx
      exact hx)

@[reassoc (attr := simp)]
lemma row_ι (h : IsGrid E s) (y : Y _⦋0⦌) :
    h.row y ≫ (wideSubcategory C E).ι = lift (𝟙 X) (const y) ≫ s := rfl

private lemma yoneda_const {d : SimplexCategoryᵒᵖ} (x : X.obj d) (y : Y _⦋0⦌) :
    yonedaEquiv.symm ((const y).app _ x) = const y := by
  rw [← yonedaEquiv_symm_comp, comp_const]

variable [Quasicategory C]

/-- The row at any parameter vertex is the canonical covariant functor on that row. -/
lemma transfer_row (h : IsGrid E s) (y : Y _⦋0⦌) :
    lift (𝟙 X) (const (opObjEquiv.symm y)) ≫ h.transfer = h.row y ≫ covariant E := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  change lift (lower d.unop ≫ yonedaEquiv.symm x)
    (upper d.unop ≫ yonedaEquiv.symm ((const y).app _ x)) ≫ s =
    lower d.unop ≫ yonedaEquiv.symm ((lift (𝟙 X) (const y) ≫ s).app _ x)
  rw [yoneda_const, comp_const, ← yonedaEquiv_symm_comp, comp_lift_assoc, comp_lift_assoc,
    Category.comp_id, comp_const, comp_const]

/-- The column at any vertex is exactly the reindexed contravariant functor. -/
lemma transfer_column (h : IsGrid E s) (hE : IsGeometricSetup C E) (x : X _⦋0⦌) :
    lift (const x) (𝟙 Y.op) ≫ h.transfer =
      opFunctor.map (lift (const x) (𝟙 Y) ≫ s) ≫ contravariant hE := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext ?_)
  change lift (lower d.unop ≫ yonedaEquiv.symm ((const x).app _ y))
    (upper d.unop ≫ yonedaEquiv.symm (opObjEquiv y)) ≫ s =
    upper d.unop ≫ yonedaEquiv.symm ((lift (const x) (𝟙 Y) ≫ s).app _ (opObjEquiv y))
  rw [yoneda_const, comp_const, ← yonedaEquiv_symm_comp, comp_lift_assoc, comp_lift_assoc,
    Category.comp_id, comp_const, comp_const]

end IsGrid

end SSet.corr
