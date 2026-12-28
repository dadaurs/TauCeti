/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckSquare

/-!
# The two factorizations of a Beck–Chevalley diagonal

For the triangle going first along the covariant edge and then along
the contravariant one, the square computing its composite is exactly
the input square. For the opposite triangle it is constant at the
pullback object. Thus the common diagonal has the two given projections
as its legs, with no changes of representatives.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.IsGrid

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {p : Δ[1] ⊗ Δ[1] ⟶ C}

lemma beckChevalley_simplex (h : IsGrid E p) {n : SimplexCategory}
    (a b : n ⟶ ⦋1⦌) :
    (yonedaEquiv (lift (stdSimplex.map a) (stdSimplex.map b) ≫ h.beckChevalley)).val =
      lift (lower n ≫ stdSimplex.map a)
        (upper n ≫ stdSimplex.map (SimplexCategory.rev.map b)) ≫ p := by
  rw [beckChevalley, lift_whiskerLeft_assoc, stdSimplex.map_comp_opIso_inv,
    yonedaEquiv_comp]
  change (h.transfer.app _ (yonedaEquiv (stdSimplex.map a),
    yonedaEquiv ((stdSimplex.opIso n).inv ≫
      opFunctor.map (stdSimplex.map (SimplexCategory.rev.map b))))).val = _
  rw [transfer_app, stdSimplex.yonedaEquiv_opIso_inv_comp_opFunctor_map,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma beckChevalley_diagonal (h : IsGrid E p) :
    (yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ h.beckChevalley)).val =
      lift (lower ⦋1⦌) (upper ⦋1⦌) ≫ p := by
  have hw := h.beckChevalley_simplex (𝟙 _) (𝟙 _)
  erw [SimplexCategory.rev.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.comp_id] at hw
  exact hw

lemma fstLeg_diagonal (h : IsGrid E p) :
    fstLeg (yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ h.beckChevalley)) = (square.edgeSnd p 0).edge := by
  have hl : left ≫ lower.{u} ⦋1⦌ = const (stdSimplex.const 1 0 _) := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have hu : left ≫ upper.{u} ⦋1⦌ = 𝟙 _ :=
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ upper_left)
  rw [fstLeg, beckChevalley_diagonal, comp_lift_assoc, hl, hu, square.edgeSnd_edge]

lemma sndLeg_diagonal (h : IsGrid E p) :
    sndLeg (yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ h.beckChevalley)) = (square.edgeFst p 0).edge := by
  have hu : right ≫ upper.{u} ⦋1⦌ = const (stdSimplex.const 1 0 _) := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have hl : right ≫ lower.{u} ⦋1⦌ = 𝟙 _ :=
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ lower_right)
  rw [sndLeg, beckChevalley_diagonal, comp_lift_assoc, hl, hu, square.edgeFst_edge]

private lemma ι_eq_lift (i : Fin 2) :
    prodStdSimplex₁.ι.{u} (p := 1) i = lift (stdSimplex.σ i) (stdSimplex.σ i.rev) := by
  apply yonedaEquiv.injective
  rw [prodStdSimplex₁.yonedaEquiv_ι]
  apply prodStdSimplex.objEquiv.injective
  ext j : 2
  fin_cases i <;> fin_cases j <;> rfl

lemma beckChevalley_triangle (h : IsGrid E p) (i : Fin 2) :
    (yonedaEquiv (prodStdSimplex₁.ι i ≫ h.beckChevalley)).val =
      lift (lower ⦋2⦌ ≫ stdSimplex.σ i) (upper ⦋2⦌ ≫ stdSimplex.σ i) ≫ p := by
  rw [ι_eq_lift]
  have hw := h.beckChevalley_simplex (SimplexCategory.σ i) (SimplexCategory.σ i.rev)
  rw [SimplexCategory.rev_map_σ, Fin.rev_rev] at hw
  exact hw

private lemma pullback_ι (h : IsGrid E p) (i : Fin 2) :
    pullback (yonedaEquiv (prodStdSimplex₁.ι i ≫ h.beckChevalley)) =
      lift (fst _ _ ≫ stdSimplex.δ 2 ≫ stdSimplex.σ i)
        (snd _ _ ≫ stdSimplex.δ 2 ≫ stdSimplex.σ i) ≫ p := by
  rw [pullback, beckChevalley_triangle, comp_lift_assoc, middle, ← Category.assoc,
    rect_lower, Category.assoc, ← Category.assoc (rect _ _ _), rect_upper, Category.assoc,
    SimplexCategory.rev_map_δ]
  rfl

/-- The composition of a direct image and an inverse image uses the supplied square. -/
lemma pullback_ι_one (h : IsGrid E p) :
    pullback (yonedaEquiv (prodStdSimplex₁.ι 1 ≫ h.beckChevalley)) = p := by
  have he : stdSimplex.δ.{u} 2 ≫ stdSimplex.σ 1 = 𝟙 Δ[1] := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  rw [pullback_ι, he, Category.comp_id, Category.comp_id, lift_fst_snd, Category.id_comp]

/-- The composition in the opposite order is the tautological factorization by the legs. -/
lemma pullback_ι_zero (h : IsGrid E p) :
    pullback (yonedaEquiv (prodStdSimplex₁.ι 0 ≫ h.beckChevalley)) =
      const (square.vertex p 0 0) := by
  have he : stdSimplex.δ.{u} 2 ≫ stdSimplex.σ 0 = (const (stdSimplex.const 1 0 _) : Δ[1] ⟶ _) := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  rw [pullback_ι, he, comp_const, comp_const, square.vertex_def, yonedaEquiv_comp, ← const_comp]
  rfl

end SSet.corr.IsGrid
