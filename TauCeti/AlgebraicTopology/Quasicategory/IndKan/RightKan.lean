/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Functor
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small

/-!
# Functorial right Kan extensions from small full subcategories

Suppose that `C` is small and `D` admits small limits. For every full inclusion
`i : A ⟶ C`, we construct a right Kan extension functor `Fun(A, D) ⟶ Fun(C, D)`.
The composite with restriction is strictly the identity. The construction applies
with `C` and `D` in a common larger universe.
-/

public section

universe w u

open CategoryTheory MonoidalClosed MorphismProperty Simplicial

namespace SSet

variable {A C D : SSet.{max w u}} [HasLimitsOfSize.{w, u} D]
  [Small.{w} (Σ n : ℕ, C _⦋n⦌)]

/-- Every diagram on a small shape with values in a complete quasicategory
admits the limits needed for pointwise right Kan extension to a small shape. -/
theorem rightKanExtendable_eq_top_of_small [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
    (i : A ⟶ C) : rightKanExtendable D i = ⊤ := by
  rw [rightKanExtendable_def]
  refine top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun F _ b ↦ ?_)
  have := comma.small_sigma.{w} i b
  exact HasLimitsOfSize.exists_isLimit_of_small.{w, u} _

namespace rightKanExtensions

variable (D) [Quasicategory C] [Quasicategory D] (P : C _⦋0⦌ → Prop)

/-- Restriction of right Kan extensions lands by a trivial fibration on the entire
functor quasicategory of the full subcategory. -/
theorem rlp_pre_of_small :
    (monomorphisms SSet.{max w u}).rlp
      ((rightKanExtensions D (C.fullEnhancedSubcategory P).ι).ι ≫
        (pre (C.fullEnhancedSubcategory P).ι).app D) := by
  have (n : ℕ) : Small.{w} ((C.fullEnhancedSubcategory P : SSet) _⦋n⦌) := by
    have := small_obj_of_small_sigma.{w} C n
    exact small_of_injective Subtype.val_injective
  have : IsIso (rightKanExtendable D (C.fullEnhancedSubcategory P).ι).ι := by
    rw [rightKanExtendable_eq_top_of_small.{w, u}]
    infer_instance
  rw [← restriction_ι, cancel_right_of_respectsIso (monomorphisms SSet).rlp]
  exact rlp_restriction D P

/-- The right Kan extension functor, as a map of functor quasicategories. -/
noncomputable def functorOfSmall :
    (ihom (C.fullEnhancedSubcategory P : SSet)).obj D ⟶ (ihom C).obj D :=
  Subcomplex.extensionFunctor (rlp_pre_of_small.{w, u} D P) ≫
    (rightKanExtensions D (C.fullEnhancedSubcategory P).ι).ι

/-- Restriction of the right Kan extension functor recovers the entire family. -/
@[reassoc (attr := simp)]
theorem functorOfSmall_pre :
    functorOfSmall.{w, u} D P ≫ (pre (C.fullEnhancedSubcategory P).ι).app D = 𝟙 _ := by
  rw [functorOfSmall, Category.assoc, Subcomplex.extensionFunctor_ι_pre]

/-- Evaluation of the right Kan extension functor computes the pointwise limit. -/
theorem isLimit_pointwiseCone_functorOfSmall
    (F : (C.fullEnhancedSubcategory P : SSet) ⟶ D) (b : C _⦋0⦌) :
    slice.IsLimit _ (comma.pointwiseCone (C.fullEnhancedSubcategory P).ι b
      (ihomObj₀Equiv C D ((functorOfSmall.{w, u} D P).app _ ((ihomObj₀Equiv _ D).symm F))) rfl) :=
  (mem_rightKanExtensions_obj_zero_iff _).1
    ((Subcomplex.extensionFunctor (rlp_pre_of_small.{w, u} D P)).app _
      ((ihomObj₀Equiv _ D).symm F)).property b

end rightKanExtensions

end SSet
