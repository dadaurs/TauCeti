/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Equivalence
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.CategoryTheory.Functor.Currying
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition

/-!
# Restricted diagonals with reversed auxiliary directions

The comparison for a simplicial family of bisimplicial sets can be applied directly
to the diagonal evaluated on the three equal degrees. Its formula then uses the
bisimplicial Yoneda lemma in the two distinguished directions.

Apply this to any number of auxiliary directions by taking their simultaneous
diagonal with an arbitrary subset of them reversed. There is no finiteness or
fibrancy hypothesis. Reversals affect only the simplicial operators, so the
formula on simplices remains the usual restriction to the upper triangle.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorems 4.27 and 5.4.
-/

open CategoryTheory Opposite Simplicial CategoryTheory.Prod

universe u

namespace TauCeti

variable (X : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u)

/-- Evaluating a simplicial family of bisimplicial sets on the diagonal. -/
@[expose]
public def familyDiagonal : SSet.{u} :=
  (𝟭 SimplexCategoryᵒᵖ).prod' (Functor.diag _) ⋙ Functor.uncurry.obj X

/-- The Yoneda lemma identifies the source of family restriction with the
ordinary diagonal, naturally in the joint degree. -/
public def familyDiagonalIso :
    bisimplex.op.prod' X ⋙ Functor.hom _ ≅ familyDiagonal X :=
  NatIso.ofComponents (fun n => (bisimplexHomEquiv (X.obj n) n.unop).toIso)
    fun {m n} θ => by
      refine ConcreteCategory.hom_ext _ _ fun σ => ?_
      change bisimplexHomEquiv (X.obj n) n.unop (bisimplex.map θ.unop ≫ σ ≫ X.map θ) =
        (X.obj n).map (θ ×ₘ θ)
          ((X.map θ).app (m, m) (bisimplexHomEquiv (X.obj m) m.unop σ))
      rw [← bisimplexHomEquiv_comp]
      let ψ : bisimplex.obj m.unop ⟶ X.obj n := σ ≫ X.map θ
      have h := (bisimplexOpCompYonedaObjIso (X.obj n)).hom.naturality_apply θ ψ
      erw [bisimplexOpCompYonedaObjIso_hom_app_apply,
        bisimplexOpCompYonedaObjIso_hom_app_apply] at h
      exact h

public lemma familyDiagonalIso_inv_app_apply (n : SimplexCategoryᵒᵖ)
    (x : (X.obj n).obj (n, n)) :
    (familyDiagonalIso X).inv.app n x = (bisimplexHomEquiv (X.obj n) n.unop).symm x :=
  (rfl)

section Multisimplicial

variable {I : Type*} (L : Set I) [DecidablePred (· ∈ L)]

/-- Insert the same simplex degree in every auxiliary direction, conjugating
the simplex operator by order reversal in directions belonging to `L`. -/
@[expose]
public def signedParameter : SimplexCategoryᵒᵖ ⥤ (I → SimplexCategoryᵒᵖ) where
  obj m _ := m
  map θ i := if i ∈ L then (SimplexCategory.rev.map θ.unop).op else θ
  map_id m := by
    apply Pi.ext
    intro i
    split
    · rw [unop_id, SimplexCategory.rev.map_id, op_id]
      rfl
    · rfl
  map_comp f g := by
    apply Pi.ext
    intro i
    rw [Pi.comp_apply]
    split
    · rw [unop_comp, SimplexCategory.rev.map_comp, op_comp]
    · rfl

variable (Y : (I → SimplexCategoryᵒᵖ) ⥤ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u)

/-- Restrict the two distinguished axes of a multisimplicial set to the upper
triangle, retaining all auxiliary directions and reversing the ones in `L`. -/
@[expose]
public def multiRestrictedDiagonalMap :
    familyDiagonal (signedParameter L ⋙ Y) ⟶
      compactificationBisimplex.op.prod' (signedParameter L ⋙ Y) ⋙ Functor.hom _ :=
  (familyDiagonalIso _).inv ≫ familyRestrictedDiagonalMap _

/-- A simultaneous simplicial operator acts via the ordinary operator on the
two distinguished axes, and via the reversed operator on each axis of `L`. -/
public lemma familyDiagonal_signedParameter_map_apply {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (x : (Y.obj (fun _ => m)).obj (m, m)) :
    (familyDiagonal (signedParameter L ⋙ Y)).map θ x =
      (Y.obj (fun _ => n)).map (θ ×ₘ θ) ((Y.map
        (fun i => if i ∈ L then (SimplexCategory.rev.map θ.unop).op else θ)).app (m, m) x) :=
  (rfl)

/-- On a compactification bisimplex the image is obtained by applying its
coordinate maps to the two distinguished directions. -/
public lemma multiRestrictedDiagonalMap_app_app_apply {n : SimplexCategoryᵒᵖ}
    (x : (Y.obj (fun _ => n)).obj (n, n)) (pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
    (a : (compactificationBisimplex.{u}.obj n.unop).obj pq) :
    (((multiRestrictedDiagonalMap L Y).app n x).app pq a) =
      (Y.obj (fun _ => n)).map
        ((compactificationBisimplex.objEquiv a).val.1.op ×ₘ
          (compactificationBisimplex.objEquiv a).val.2.op) x := by
  change ((familyDiagonalIso (signedParameter L ⋙ Y)).inv.app n x).app pq
    ((compactificationBisimplexToBisimplex.app n.unop).app pq a) = _
  erw [familyDiagonalIso_inv_app_apply, bisimplexHomEquiv_symm_apply_app,
    bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app]
  rfl

/-- The restricted-diagonal comparison is a categorical equivalence in the
presence of arbitrary, possibly reversed, auxiliary directions. -/
public theorem multiRestrictedDiagonalMap_isEquivalence_hoFunctor
    (Q : SSet.{u}) [Q.Quasicategory] :
    (SSet.hoFunctor.map
      ((MonoidalClosed.pre (multiRestrictedDiagonalMap L Y)).app Q)).toFunctor.IsEquivalence := by
  unfold multiRestrictedDiagonalMap
  exact (SSet.isEquivalence_hoFunctor_map_pre_comp_iff _ _ Q
    (SSet.isEquivalence_hoFunctor_map_pre_of_isIso _ Q)).2
      (familyRestrictedDiagonalMap_isEquivalence_hoFunctor _ Q)

end Multisimplicial

end TauCeti
