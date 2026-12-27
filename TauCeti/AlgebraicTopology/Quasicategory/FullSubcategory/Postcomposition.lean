/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Functors with values in a full subcategory

Let `C_P` be the full subcategory of a simplicial set `C` on the vertices satisfying a property `P`.
A family of maps `K ⟶ C` whose members take values in `P` is a family of maps `K ⟶ C_P`
(`SSet.exists_lift_ihom_fullEnhancedSubcategory`). Hence `Fun(K, C_P) ⟶ Fun(K, C)` identifies
`Fun(K, C_P)` with a full subcategory, and is fully faithful.
-/

public section

open CategoryTheory MonoidalClosed Opposite Simplicial

universe u

namespace SSet

variable {K C Z : SSet.{u}} {P : C _⦋0⦌ → Prop}

/-- A family of maps `K ⟶ C` with values in a full subcategory is a family of maps to this
subcategory. -/
lemma exists_lift_ihom_fullEnhancedSubcategory (l : Z ⟶ (ihom K).obj C)
    (hP : ∀ z k, P ((ihomObj₀Equiv _ C (l.app _ z)).app _ k)) :
    ∃ m : Z ⟶ (ihom K).obj (C.fullEnhancedSubcategory P : SSet),
      m ≫ (ihom K).map (C.fullEnhancedSubcategory P).ι = l := by
  refine ⟨curry (Subcomplex.lift (uncurry l) ((range_le_fullEnhancedSubcategory_iff _ _).2
    fun x ↦ ?_)), ?_⟩
  · have h := hP x.2 x.1
    rwa [ihomObj₀Equiv_app_vertex] at h
  · rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]

/-- The maps `K ⟶ C` with values in a full subcategory form a full subcategory of `Fun(K, C)`. -/
lemma range_ihom_map_fullEnhancedSubcategory_ι :
    Subcomplex.range ((ihom K).map (C.fullEnhancedSubcategory P).ι) =
      ((ihom K).obj C).fullEnhancedSubcategory
        fun F ↦ ∀ k, P ((ihomObj₀Equiv K C F).app _ k) := by
  obtain ⟨m, hm⟩ := exists_lift_ihom_fullEnhancedSubcategory (P := P)
    (((ihom K).obj C).fullEnhancedSubcategory
      fun F ↦ ∀ k, P ((ihomObj₀Equiv K C F).app _ k)).ι
    fun F ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 F.property
  refine range_eq_fullEnhancedSubcategory_of_lift _ _ (fun F k ↦ ?_) m hm
  rw [ihomObj₀Equiv_ihom_map_app, NatTrans.comp_app_apply]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (((ihomObj₀Equiv _ _ F).app _ k).property)

/-- Postcomposition with the inclusion of a full subcategory is fully faithful. -/
instance isFullyFaithful_ihom_map_fullEnhancedSubcategory_ι (P : C _⦋0⦌ → Prop) :
    IsFullyFaithful ((ihom K).map (C.fullEnhancedSubcategory P).ι) := by
  let i := (ihom K).map (C.fullEnhancedSubcategory P).ι
  have : Mono i := by
    have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction K)
    infer_instance
  have : IsFullyFaithful (Subcomplex.range i).ι := by
    rw [range_ihom_map_fullEnhancedSubcategory_ι]
    infer_instance
  have h : IsFullyFaithful (Subcomplex.toRange i ≫ (Subcomplex.range i).ι) := inferInstance
  rwa [Subcomplex.toRange_ι] at h

end SSet
