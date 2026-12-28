/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesianization.Cofinality
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Reindexing higher cartesianizations

A join-preserving map out of a finite poset restricts right Kan extensions along principal
embeddings. In the presence of parameters, this follows by applying the unparameterized
result at every vertex.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, Remarks 5.15 and 5.22.
-/

public section

universe u

open CategoryTheory CategoryTheory.Cartesianization MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial

namespace SSet.Cartesianization

variable {P R : Type u} [SemilatticeSup P] [OrderTop P] [Finite P]
    [SemilatticeSup R] [OrderTop R] (f : P →o R) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    {C D : SSet.{u}} [Quasicategory C]

include hf

/-- The limiting property of the right Kan cone at a direct image is exactly the limiting
property of the reindexed cone at the original upper set. -/
theorem isLimit_reindex_iff (U : Shape P) (G : nerve (Shape R) ⟶ C) :
    slice.IsLimit _ (comma.pointwiseCone (principal P) (nerveEquiv.symm U)
      (nerveMap (Shape.map f).monotone.functor ≫ G) rfl) ↔
    slice.IsLimit _ (comma.pointwiseCone (principal R)
      (nerveEquiv.symm (Shape.map f U)) G rfl) := by
  have : Quasicategory (comma (principal R) (nerveEquiv.symm (Shape.map f U))) :=
    comma.quasicategory (principal R) (nerveEquiv.symm (Shape.map f U))
  let p := comma.π (principal R) (nerveEquiv.symm (Shape.map f U)) ≫ principal R ≫ G
  have h : reindexComma f U ≫ p ≫ 𝟙 _ = comma.π (principal P) (nerveEquiv.symm U) ≫
      principal P ≫ nerveMap (Shape.map f).monotone.functor ≫ G := by
    unfold p
    erw [Category.comp_id, reindexComma_π_assoc, principal_map_assoc]
  erw [← slice.isLimit_map_iff_of_isFinal_op (isFinal_op_reindexComma f hf U) h
    (comma.pointwiseCone (principal R) (nerveEquiv.symm (Shape.map f U)) G rfl)]
  refine iff_of_eq (congrArg (slice.IsLimit _) ?_)
  apply slice.objEquiv.injective
  refine Subtype.ext ?_
  erw [slice.objEquiv_map_app_coe, comma.objEquiv_pointwiseCone_coe,
    comma.objEquiv_pointwiseCone_coe, Category.comp_id, map_reindexComma_coneMap_assoc]

/-- A strict right Kan extension along the principal embedding restricts along every map
preserving binary joins. -/
theorem mem_rightKanExtensions_reindex {G : nerve (Shape R) ⟶ C}
    (hG : (ihomObj₀Equiv _ _).symm G ∈ (rightKanExtensions C (principal R)).obj _) :
    (ihomObj₀Equiv _ _).symm (nerveMap (Shape.map f).monotone.functor ≫ G) ∈
      (rightKanExtensions C (principal P)).obj _ := by
  rw [mem_rightKanExtensions_iff] at hG ⊢
  intro b
  obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective b
  exact (isLimit_reindex_iff f hf U G).2 (hG _)

variable [Quasicategory D]

/-- Parametrized cartesianizations are preserved by reindexing, even when the parameters
themselves change by an arbitrary map. -/
theorem mem_rightKanExtensions_reindex_tensorHom {E : SSet.{u}} [Quasicategory E] (a : E ⟶ D)
    {G : nerve (Shape R) ⊗ D ⟶ C}
    (hG : (ihomObj₀Equiv _ _).symm G ∈ (rightKanExtensions C (principal R ▷ D)).obj _) :
    (ihomObj₀Equiv _ _).symm ((nerveMap (Shape.map f).monotone.functor ⊗ₘ a) ≫ G) ∈
      (rightKanExtensions C (principal P ▷ E)).obj _ := by
  rw [mem_rightKanExtensions_whiskerRight_iff] at hG ⊢
  intro e
  have h := mem_rightKanExtensions_reindex f hf (hG (a.app _ e))
  rw [comp_lift_assoc, Category.comp_id, comp_const] at h
  rw [tensorHom_def_assoc, lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.id_comp,
    const_comp]
  exact h

end SSet.Cartesianization
