/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
public import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model

/-!
# Right Kan extension along small diagrams in a larger universe

The comma simplicial set between small shapes is small, since each simplex is
specified by a simplex in the source and a simplex one dimension higher in the
target. Consequently a large quasicategory with small limits admits the right
Kan extensions indexed by these shapes. For a full subcategory the extension
can be chosen to agree strictly with the original diagram.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

variable {A B : SSet.{u}}

/-- A small indexing simplicial set has small sets of simplices in each degree. -/
lemma small_obj_of_small_sigma (A : SSet.{u}) [Small.{w} (Σ n : ℕ, A _⦋n⦌)] (n : ℕ) :
    Small.{w} (A _⦋n⦌) :=
  small_of_injective (f := Sigma.mk (β := fun m : ℕ ↦ A _⦋m⦌) n) sigma_mk_injective

/-- Comma diagrams of maps between small simplicial sets are small. -/
theorem comma.small_sigma (i : A ⟶ B) (b : B _⦋0⦌)
    [Small.{w} (Σ n : ℕ, A _⦋n⦌)] [Small.{w} (Σ n : ℕ, B _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, (comma i b) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((comma i b) _⦋n⦌) := by
    have := small_obj_of_small_sigma.{w} A n
    have : Small.{w} ((coslice (const b : Δ[0] ⟶ B)) _⦋n⦌) := by
      rw [← yonedaEquiv_symm_zero]
      have : Small.{w} ((SimplexCategory.vertexJoin.op ⋙ B) _⦋n⦌) :=
        small_obj_of_small_sigma.{w} B (n + 1)
      exact small_of_injective
        (f := fun x ↦ (((cosliceModelIso b).hom.app _ x).val : B _⦋n + 1⦌))
        fun x y h ↦ (mono_iff_injective ((cosliceModelIso b).hom.app _)).1
          inferInstance (Subtype.ext h)
    apply small_of_injective (f := fun x : (comma i b) _⦋n⦌ ↦
      ((π i b).app _ x, (toCoslice i b).app _ x))
    intro x y h
    apply yonedaEquiv.symm.injective
    apply (isPullback i b).hom_ext
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      exact congrArg _ (congrArg Prod.fst h)
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      exact congrArg _ (congrArg Prod.snd h)
  infer_instance

section

variable {K C D : SSet.{max w u}}

/-- Small completeness also covers diagrams whose indexing simplicial set lives
in the ambient universe and has a small type of simplices. -/
theorem HasLimitsOfSize.exists_isLimit_of_small [C.HasLimitsOfSize.{w, u}]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ C) : ∃ c, slice.IsLimit p c := by
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  exact (slice.exists_isLimit_iff_of_isIso e.hom (𝟙 C) rfl).1
    (HasLimitsOfSize.exists_isLimit _)

variable [Quasicategory C] [Quasicategory D] [HasLimitsOfSize.{w, u} D]
  [Small.{w} (Σ n : ℕ, C _⦋n⦌)]

/-- Small completeness suffices for right Kan extensions along maps between small shapes. -/
theorem exists_isRightKanExtension_of_small [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    (i : K ⟶ C) (F : K ⟶ D) :
    ∃ (G : C ⟶ D) (α : Homotopy (i ≫ G) F), IsRightKanExtension i α := by
  apply exists_isRightKanExtension
  intro b
  have := comma.small_sigma.{w} i b
  exact HasLimitsOfSize.exists_isLimit_of_small.{w, u} _

/-- Every functor on a full subcategory of a small quasicategory extends strictly
to a pointwise right Kan extension if the target has small limits. -/
theorem exists_strictRightKanExtension_of_small {P : C _⦋0⦌ → Prop}
    (F : (C.fullEnhancedSubcategory P : SSet) ⟶ D) :
    ∃ (G : C ⟶ D) (h : (C.fullEnhancedSubcategory P).ι ≫ G = F),
      ∀ b, slice.IsLimit _ (comma.pointwiseCone (C.fullEnhancedSubcategory P).ι b G h) := by
  apply exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι
  intro b _
  have (n : ℕ) : Small.{w} ((C.fullEnhancedSubcategory P : SSet) _⦋n⦌) := by
    have := small_obj_of_small_sigma.{w} C n
    exact small_of_injective Subtype.val_injective
  have := comma.small_sigma.{w} (C.fullEnhancedSubcategory P).ι b
  exact HasLimitsOfSize.exists_isLimit_of_small.{w, u} _

end

end SSet
