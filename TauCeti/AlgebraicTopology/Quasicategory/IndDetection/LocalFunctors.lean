/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Localization
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Restricting the universal property of a localization

A localization induces a categorical equivalence on functors satisfying a replete
property, with the source property detected after precomposition. On this full
subcategory, the marking can be replaced by any other family testing the same
inversion condition.
-/

public section

open CategoryTheory MonoidalClosed Simplicial

universe u

namespace SSet

variable {C D E : SSet.{u}} {W V : Set (C _⦋1⦌)}
    {P : ((ihom C).obj E) _⦋0⦌ → Prop}

/-- Combine the property of inverting a marking with a further vertex
condition and replace the marking by an equivalent test on these vertices. -/
private noncomputable def invertingTestIso
    (h : ∀ x, P x → (W ⊆ invertedEdges (ihomObj₀Equiv C E x) ↔
      V ⊆ invertedEdges (ihomObj₀Equiv C E x))) :
    ((functorsInverting W E : SSet).fullEnhancedSubcategory fun x ↦ P x.val : SSet) ≅
      (((ihom C).obj E).fullEnhancedSubcategory fun x ↦ P x ∧
        V ⊆ invertedEdges (ihomObj₀Equiv C E x) : SSet) where
  hom := Subcomplex.lift (Subcomplex.ι _ ≫ Subcomplex.ι _) <| by
    rw [range_le_fullEnhancedSubcategory_iff]
    rintro ⟨⟨x, hx⟩, hx'⟩
    rw [mem_fullEnhancedSubcategory_obj_zero_iff] at hx'
    have hp : P x := hx'
    refine ⟨hp, (h x hp).1 fun w hw ↦ ?_⟩
    exact ((Edge.mk' w).mem_invertedEdges_iff _).2
      ((mem_functorsInverting_obj_zero_iff _ _).1 hx w hw)
  inv := Subcomplex.lift (Subcomplex.lift (Subcomplex.ι _) (by
      rw [range_le_functorsInverting_iff]
      rintro ⟨x, hx⟩ w hw
      obtain ⟨hp, hv⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hx
      exact ((Edge.mk' w).mem_invertedEdges_iff _).1 ((h x hp).2 hv hw))) <| by
    rw [range_le_fullEnhancedSubcategory_iff]
    rintro ⟨x, hx⟩
    exact ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hx).1
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono (Subcomplex.ι _)]
    simp
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp

/-- Precomposition with a localization gives a categorical equivalence from
functors satisfying `Q` onto those satisfying `P` and inverting `V`, if `Q`
is detected by `P` after precomposition and `V` tests inversion of the original
marking for functors satisfying `P`. The target condition must be replete. -/
theorem IsLocalization.exists_precomp_of_property [E.Quasicategory]
    {f : C ⟶ D} (hf : IsLocalization f W) (hP : IsClosedUnderEquivalences P)
    {Q : ((ihom D).obj E) _⦋0⦌ → Prop}
    (hQ : ∀ x, Q x ↔ P (((pre f).app E).app _ x))
    (h : ∀ x, P x → (W ⊆ invertedEdges (ihomObj₀Equiv C E x) ↔
      V ⊆ invertedEdges (ihomObj₀Equiv C E x))) :
    let A := ((ihom D).obj E).fullEnhancedSubcategory Q
    let B := ((ihom C).obj E).fullEnhancedSubcategory fun x ↦ P x ∧
      V ⊆ invertedEdges (ihomObj₀Equiv C E x)
    ∃ Φ : (A : SSet) ⟶ (B : SSet), Φ ≫ B.ι = A.ι ≫ (pre f).app E ∧
      QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
        (ObjectProperty.homMk Φ) := by
  intro A B
  let F := functorsInverting.precomp f hf.isIso_homotopyCategoryHomMk_map E
  let R : (functorsInverting W E : SSet) _⦋0⦌ → Prop := fun x ↦ P x.val
  have he := (hf.isCategoricalEquivalence E).fullEnhancedSubcategory_map R
    fun _ _ e he ↦ (isClosedUnderEquivalences_iff.mp hP) (e.map (functorsInverting W E).ι)
      (he.map _)
  have hsrc : A = ((ihom D).obj E).fullEnhancedSubcategory fun x ↦ R (F.app _ x) := by
    ext n x
    rw [mem_fullEnhancedSubcategory_obj_iff, mem_fullEnhancedSubcategory_obj_iff]
    refine forall_congr' fun i ↦ (hQ _).trans ?_
    change P _ ↔ P ((functorsInverting W E).ι.app _ (F.app _ _))
    rw [← NatTrans.comp_app_apply, functorsInverting.precomp_ι]
  let i := Subcomplex.isoOfPreimageEq (Iso.refl ((ihom D).obj E))
    (A := A) (B := ((ihom D).obj E).fullEnhancedSubcategory fun x ↦ R (F.app _ x))
    (by rw [Iso.refl_inv, Subcomplex.preimage_id, hsrc])
  let j := invertingTestIso h
  let F' := fullEnhancedSubcategory.map (P := fun x ↦ R (F.app _ x))
    (Q := R) F fun _ h ↦ h
  refine ⟨i.hom ≫ F' ≫ j.hom, ?_, ?_⟩
  · simp [F', F, R, i, j, invertingTestIso, B]
  · exact (QCat.IsCategoricalEquivalence.iff_of_comm_iso i j.symm
      (by simp [F', F, R])).2 he

end SSet
