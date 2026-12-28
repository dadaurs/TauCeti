/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpan
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Duality
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramReindex

/-!
# Reversing admissibility of a leg

Reversing the span index interchanges the two legs and the two boundary
values. The resulting isomorphism of anima swaps a predicate on the right
leg with the same predicate on the left leg.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.spanAnima

variable {C K : SSet.{u}}

@[reassoc]
lemma left_reverse : left ≫ reverseShape.{u} ⦋1⦌ = right := by
  apply yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  match i with
  | 0 | 1 => rfl

@[reassoc]
lemma right_reverse : right ≫ reverseShape.{u} ⦋1⦌ = left := by
  rw [← left_reverse, Category.assoc, reverseShape_twice, Category.comp_id]

@[reassoc]
lemma reverse_upper : reverseShape.{u} ⦋1⦌ ≫ upper ⦋1⦌ = lower ⦋1⦌ := by
  ext n z
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact Fin.rev_rev _

/-- The flip of the two endpoints. -/
noncomputable def swapTips : (∂Δ[1] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
  boundary.descOne (yonedaEquiv (boundary.ι 0)) (yonedaEquiv (boundary.ι 1))

@[reassoc]
lemma face_swapTips (i : Fin 2) : boundary.ι i ≫ swapTips.{u} = boundary.ι i.rev := by
  unfold swapTips
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [boundary.ι_zero_comp_descOne, Equiv.symm_apply_apply]
    rfl
  · rw [boundary.ι_one_comp_descOne, Equiv.symm_apply_apply]
    rfl

lemma swapTips_twice : swapTips.{u} ≫ swapTips = 𝟙 _ := by
  apply boundary.hom_ext
  intro i
  rw [face_swapTips_assoc, face_swapTips, Fin.rev_rev, Category.comp_id]

lemma swapTips_descOne (x y : C _⦋0⦌) :
    swapTips ≫ boundary.descOne x y = boundary.descOne y x := by
  apply boundary.hom_ext
  intro i
  rw [face_swapTips_assoc, boundary.ι_descOne, boundary.ι_descOne]
  fin_cases i <;> rfl

lemma tips_reverse :
    boundary.descOne (tip 0) (tip 1) ≫ reverseShape.{u} ⦋1⦌ =
      swapTips ≫ boundary.descOne (tip 0) (tip 1) := by
  rw [swapTips_descOne]
  apply boundary.hom_ext
  intro i
  rw [boundary.ι_descOne_assoc, boundary.ι_descOne]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change const (tip 1) ≫ _ = const (tip 0)
    rw [const_comp]
    rfl
  · change const (tip 0) ≫ _ = const (tip 1)
    rw [const_comp]
    rfl

/-- Spans with a condition on their left leg. -/
noncomputable abbrev leftAnima (E : Set (C _⦋1⦌)) (x y : C _⦋0⦌) : SSet.{u} :=
  diagramAnima (boundary.descOne (tip 0) (tip 1)) (boundary.descOne x y)
    (fun f ↦ yonedaEquiv (left ≫ f) ∈ E)

variable [Quasicategory C] (E : Set (C _⦋1⦌)) (x y : C _⦋0⦌)

/-- Interchanging the legs gives an isomorphism of the span anima. -/
noncomputable def reverseIso : spanAnima E y x ≅ leftAnima E x y :=
  diagramAnima.reindexIso
    ⟨reverseShape _, reverseShape _, reverseShape_twice _, reverseShape_twice _⟩
    ⟨swapTips, swapTips, swapTips_twice, swapTips_twice⟩
    tips_reverse (swapTips_descOne y x) (fun f ↦ by
      change _ ↔ yonedaEquiv (left ≫ reverseShape _ ≫ f) ∈ _
      rw [left_reverse_assoc])

lemma homEquiv_reverseIso_hom (g : K ⟶ spanAnima E y x) :
    (diagramAnima.homEquiv _ _ _ (g ≫ (reverseIso E x y).hom)).val =
      reverseShape ⦋1⦌ ▷ K ≫ (diagramAnima.homEquiv _ _ _ g).val := by
  simp only [reverseIso, diagramAnima.reindexIso, diagramAnima.homEquiv_reindex]

end SSet.corr.spanAnima
