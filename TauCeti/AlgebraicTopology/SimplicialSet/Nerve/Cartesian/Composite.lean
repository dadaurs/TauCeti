/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Edges
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Triangle

/-!
# The diagonal of a restricted cartesian edge

On the restricted diagonal of the cartesian bisimplicial nerve, the comparison to
the ordinary nerve sends a pair of arrows to their composite. This follows by
evaluating on the canonical triangle of the restricted edge. Consequently the
factorization hypothesis is precisely surjectivity on edges.
-/

open CategoryTheory ComposableArrows Opposite Simplicial
open CategoryTheory.Prod

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

private lemma restrictedCartesianNerveToNerve_app_restriction
    (F : (GridClass.cartesian E₁ E₂).squareNerve _⦋1⦌) :
    (GridClass.cartesian E₁ E₂).restrictedDiagonalToNerve.app (op ⦋1⦌)
      ((restrictedDiagonalMap (GridClass.cartesian E₁ E₂).biNerve).app (op ⦋1⦌)
        ((bisimplexHomEquiv (GridClass.cartesian E₁ E₂).biNerve ⦋1⦌).symm F)) =
      CategoryTheory.Functor.diag _ ⋙ F.val := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (GridClass.cartesian E₁ E₂).toRestrictedDiagonal_comp_restrictedDiagonalToNerve
      (op ⦋1⦌)) F
  rw [NatTrans.comp_app, types_comp_apply, GridClass.toRestrictedDiagonal_app_apply,
    GridClass.squareNerveIsoDiagonal_hom_app_apply, GridClass.squareNerveToNerve_app_apply] at h
  rwa [restrictedDiagonalMap_app_apply]

variable [E₁.ContainsIdentities] [E₂.ContainsIdentities]
  (e : (restrictedDiagonal (GridClass.cartesian E₁ E₂).biNerve) _⦋1⦌)

/-- The comparison sends the canonical triangle to the string of two arrows
representing the edge. -/
public lemma restrictedCartesianNerveToNerve_app_triangle :
    (GridClass.cartesian E₁ E₂).restrictedDiagonalToNerve.app (op ⦋2⦌)
        (restrictedDiagonal.triangle e) =
      (GridClass.cartesian.edgeEquiv C E₁ E₂ e).val := by
  apply ext₂_of_arrow
  · apply congrArg (arrowEquiv (C := C))
      (a₁ := (nerve C).δ 2 ((GridClass.cartesian E₁ E₂).restrictedDiagonalToNerve.app (op ⦋2⦌)
        (restrictedDiagonal.triangle e)))
      (a₂ := mk₁ ((GridClass.cartesian.edgeEquiv C E₁ E₂ e).val.map' 0 1))
    erw [← SSet.δ_naturality_apply, restrictedDiagonal.δ_two_triangle,
      restrictedCartesianNerveToNerve_app_restriction, GridClass.cartesian.edgeEquiv_fst]
    refine ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · apply congrArg (arrowEquiv (C := C))
      (a₁ := (nerve C).δ 0 ((GridClass.cartesian E₁ E₂).restrictedDiagonalToNerve.app (op ⦋2⦌)
        (restrictedDiagonal.triangle e)))
      (a₂ := mk₁ ((GridClass.cartesian.edgeEquiv C E₁ E₂ e).val.map' 1 2))
    erw [← SSet.δ_naturality_apply, restrictedDiagonal.δ_zero_triangle,
      restrictedCartesianNerveToNerve_app_restriction, GridClass.cartesian.edgeEquiv_snd]
    refine ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On a restricted edge the comparison takes the composite of the two arrows. -/
public lemma restrictedCartesianNerveToNerve_app_one :
    (GridClass.cartesian E₁ E₂).restrictedDiagonalToNerve.app (op ⦋1⦌) e =
      mk₁ ((GridClass.cartesian.edgeEquiv C E₁ E₂ e).val.map' 0 2) := by
  have h := SSet.δ_naturality_apply (GridClass.cartesian E₁ E₂).restrictedDiagonalToNerve 1
    (restrictedDiagonal.triangle e)
  erw [restrictedDiagonal.δ_one_triangle, restrictedCartesianNerveToNerve_app_triangle] at h
  exact h.trans (mk₁_hom _).symm

/-- The comparison on restricted edges is surjective exactly when every arrow
factors as a horizontal arrow followed by a vertical arrow. -/
public theorem restrictedCartesianNerveToNerve_surjective_app_one_iff :
    Function.Surjective ((GridClass.cartesian E₁ E₂).restrictedDiagonalToNerve.app (op ⦋1⦌)) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
        ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f := by
  constructor
  · intro h X Y f
    obtain ⟨t, ht⟩ := h (mk₁ f)
    let P (s : ComposableArrows C 1) :=
      ∃ (Z : C) (q : s.left ⟶ Z) (p : Z ⟶ s.right), E₂ q ∧ E₁ p ∧ q ≫ p = s.hom
    change P (mk₁ f)
    rw [← ht, restrictedCartesianNerveToNerve_app_one]
    let F := GridClass.cartesian.edgeEquiv C E₁ E₂ t
    exact ⟨_, F.val.map' 0 1, F.val.map' 1 2, F.property.1, F.property.2,
      (F.val.map'_comp 0 1 2).symm⟩
  · intro h s
    obtain ⟨X, Y, f, rfl⟩ := mk₁_surjective s
    obtain ⟨Z, q, p, hq, hp, rfl⟩ := h f
    refine ⟨(GridClass.cartesian.edgeEquiv C E₁ E₂).symm ⟨mk₂ q p, hq, hp⟩, ?_⟩
    rw [restrictedCartesianNerveToNerve_app_one, Equiv.apply_symm_apply]
    rfl

end TauCeti
