/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckProjection

/-!
# Recognition of coherent Beck–Chevalley diagrams

A diagram on twisted arrows obtained from a two-variable diagram by
projection is admissible exactly when the two-variable diagram is a
Cartesian grid. This identifies the image of transfer on strict maps,
and gives uniqueness before passage to equivalences.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.IsGrid

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)} {m n : SimplexCategory}

lemma lower_chain (f : Double.ord m ⟶ n) :
    stdSimplex.objEquiv ((lower.{u} n).app (op m) (Double.chain f)) = firstHalf.app m ≫ f := rfl

lemma upper_chain (f : Double.ord m ⟶ n) :
    stdSimplex.objEquiv ((upper.{u} n).app (op m) (Double.chain f)) =
      firstHalf.app m ≫ SimplexCategory.rev.map f := by
  ext i : 3
  change (f.toOrderHom (Double.hi m i)).rev =
    (f.toOrderHom (Double.lo m i).rev).rev
  rw [Double.rev_lo]

lemma diagram_projection (s : X ⊗ Y ⟶ C) (x : X.obj (op n)) (y : Y.op.obj (op n)) :
    diagram (projection X Y ≫ s) (x, y) =
      lift (lower n ≫ yonedaEquiv.symm x)
        (upper n ≫ yonedaEquiv.symm (opObjEquiv y)) ≫ s := by
  ext d z
  obtain ⟨f, rfl⟩ := (Double.chainEquiv (m := d.unop) (n := n)).surjective z
  change (diagram (projection X Y ≫ s) (x, y)).app (op d.unop) (Double.chain f) =
    s.app _ ((yonedaEquiv.symm x).app _ ((lower n).app _ (Double.chain f)),
      (yonedaEquiv.symm (opObjEquiv y)).app _ ((upper n).app _ (Double.chain f)))
  erw [diagram_chain, yonedaEquiv_symm_app x, yonedaEquiv_symm_app (opObjEquiv y),
    lower_chain, upper_chain, op_comp, op_comp, X.map_comp, Y.map_comp]
  rfl

private lemma projected_simplex {s : X ⊗ Y ⟶ C}
    (h : IsAdmissible E (projection X Y ≫ s))
    (x : stdSimplex.obj n ⟶ X) (y : stdSimplex.obj n ⟶ Y) :
    IsSimplex E (lift (lower n ≫ x) (upper n ≫ y) ≫ s) := by
  have ht := h n (yonedaEquiv x, opObjEquiv.symm (yonedaEquiv y))
  rw [diagram_projection, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at ht
  exact ht

/-- The horizontal test in degree one and the central rectangle in degree two
already recover the Cartesian grid conditions. -/
theorem isAdmissible_projection_iff (s : X ⊗ Y ⟶ C) :
    IsAdmissible E (projection X Y ≫ s) ↔ IsGrid E s := by
  constructor
  · intro h
    constructor
    · intro x y
      have ht := (projected_simplex h x (const y)).mem (𝟙 _) 1 le_rfl
      erw [comp_lift_assoc, horizontal_lower_assoc, CategoryTheory.Functor.map_id,
        Category.id_comp, comp_const] at ht
      exact ht
    · intro x y
      have ht := (projected_simplex h (stdSimplex.σ 1 ≫ x) (stdSimplex.σ 1 ≫ y)).cartesian
        (SimplexCategory.δ 2) (SimplexCategory.δ 0) (by decide)
      have hσ : stdSimplex.δ.{u} 2 ≫ stdSimplex.σ 1 = 𝟙 Δ[1] := by
        apply yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
      rw [comp_lift_assoc, ← Category.assoc, rect_lower, Category.assoc,
        ← Category.assoc (rect _ _ _), rect_upper, Category.assoc,
        SimplexCategory.rev_map_δ] at ht
      change IsPullbackSquare (lift (fst _ _ ≫ stdSimplex.δ 2 ≫ stdSimplex.σ 1 ≫ x)
        (snd _ _ ≫ stdSimplex.δ 2 ≫ stdSimplex.σ 1 ≫ y) ≫ s) at ht
      rwa [reassoc_of% hσ, reassoc_of% hσ] at ht
  · intro h
    rw [← h.toTwistedArrow_transfer]
    exact isAdmissible_toTwistedArrow _

/-- The strict image consists precisely of the maps represented on twisted
arrows by diagrams pulled back along the endpoint projections. -/
noncomputable def transferEquiv (X Y C : SSet.{u}) (E : Set (C _⦋1⦌)) :
    {s : X ⊗ Y ⟶ C // IsGrid E s} ≃
      {g : X ⊗ Y.op ⟶ corr C E // ∃ s : X ⊗ Y ⟶ C, toTwistedArrow g = projection X Y ≫ s} := by
  refine Equiv.ofBijective
    (fun s ↦ ⟨s.property.transfer, s.val, s.property.toTwistedArrow_transfer⟩)
    ⟨fun s t h ↦ Subtype.ext ((transfer_injective s.property t.property).mp
      (congrArg Subtype.val h)), ?_⟩
  rintro ⟨g, s, hs⟩
  have ht : IsGrid E s := (isAdmissible_projection_iff _).mp (hs ▸ isAdmissible_toTwistedArrow g)
  refine ⟨⟨s, ht⟩, Subtype.ext ((corr.homEquiv _ _ _).injective (Subtype.ext ?_))⟩
  exact ht.toTwistedArrow_transfer.trans hs.symm

end SSet.corr.IsGrid
