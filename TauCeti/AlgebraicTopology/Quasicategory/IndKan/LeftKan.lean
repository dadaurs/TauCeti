/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Functor
public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Restriction
public import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small

/-!
# Functorial left Kan extensions from small full subcategories

Suppose that `C` is small and `D` admits small colimits. For every full inclusion
`i : A ⟶ C`, we construct a left Kan extension functor `Fun(A, D) ⟶ Fun(C, D)`.
The composite with restriction is strictly the identity. The construction applies
with `C` and `D` in a common larger universe.
-/

public section

universe w u

open CategoryTheory MonoidalClosed MorphismProperty Simplicial

namespace SSet

/-- The comma diagrams indexing left Kan extension between small shapes are small. -/
theorem leftComma.small_sigma {A B : SSet.{u}} (i : A ⟶ B) (b : B _⦋0⦌)
    [hA : Small.{w} (Σ n : ℕ, A _⦋n⦌)] [hB : Small.{w} (Σ n : ℕ, B _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, (leftComma i b) _⦋n⦌) := by
  have : Small.{w} (Σ n : ℕ, A.op _⦋n⦌) := hA
  have : Small.{w} (Σ n : ℕ, B.op _⦋n⦌) := hB
  have := comma.small_sigma.{w} (opFunctor.map i) (B.opObjEquiv.symm b)
  change Small.{w} (Σ n : ℕ, (leftComma i b).op _⦋n⦌)
  exact small_sigma_of_iso.{w} (leftComma.opIso i b)

variable {A C D : SSet.{max w u}} [HasColimitsOfSize.{w, u} D]
  [Small.{w} (Σ n : ℕ, C _⦋n⦌)]

/-- Every diagram on a small shape with values in a cocomplete quasicategory
admits the colimits needed for pointwise left Kan extension to a small shape. -/
theorem leftKanExtendable_eq_top_of_small [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
    (i : A ⟶ C) : leftKanExtendable D i = ⊤ := by
  rw [leftKanExtendable_def]
  refine top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun F _ b ↦ ?_)
  have := leftComma.small_sigma.{w} i b
  exact HasColimitsOfSize.exists_isColimit_of_small.{w, u} _

namespace leftKanExtensions

variable (D) [Quasicategory C] [Quasicategory D] (P : C _⦋0⦌ → Prop)

/-- Restriction of left Kan extensions lands by a trivial fibration on the entire
functor quasicategory of the full subcategory. -/
theorem rlp_pre_of_small :
    (monomorphisms SSet.{max w u}).rlp
      ((leftKanExtensions D (C.fullEnhancedSubcategory P).ι).ι ≫
        (pre (C.fullEnhancedSubcategory P).ι).app D) := by
  have := small_sigma_subcomplex.{w} (C.fullEnhancedSubcategory P)
  have : IsIso (leftKanExtendable D (C.fullEnhancedSubcategory P).ι).ι := by
    rw [leftKanExtendable_eq_top_of_small.{w, u}]
    infer_instance
  rw [← restriction_ι, cancel_right_of_respectsIso (monomorphisms SSet).rlp]
  exact rlp_restriction D P

/-- The left Kan extension functor, as a map of functor quasicategories. -/
noncomputable def functorOfSmall :
    (ihom (C.fullEnhancedSubcategory P : SSet)).obj D ⟶ (ihom C).obj D :=
  Subcomplex.extensionFunctor (rlp_pre_of_small.{w, u} D P) ≫
    (leftKanExtensions D (C.fullEnhancedSubcategory P).ι).ι

/-- Restriction of the left Kan extension functor recovers the entire family. -/
@[reassoc (attr := simp)]
theorem functorOfSmall_pre :
    functorOfSmall.{w, u} D P ≫ (pre (C.fullEnhancedSubcategory P).ι).app D = 𝟙 _ := by
  rw [functorOfSmall, Category.assoc, Subcomplex.extensionFunctor_ι_pre]

/-- Evaluation of the left Kan extension functor computes the pointwise colimit. -/
theorem isColimit_pointwiseCocone_functorOfSmall
    (F : (C.fullEnhancedSubcategory P : SSet) ⟶ D) (b : C _⦋0⦌) :
    coslice.IsColimit _ (leftComma.pointwiseCocone (C.fullEnhancedSubcategory P).ι b
      (ihomObj₀Equiv C D ((functorOfSmall.{w, u} D P).app _ ((ihomObj₀Equiv _ D).symm F)))) := by
  refine mem_leftKanExtensions_iff.1 ?_ b
  rw [Equiv.symm_apply_apply]
  exact ((Subcomplex.extensionFunctor (rlp_pre_of_small.{w, u} D P)).app _
    ((ihomObj₀Equiv _ D).symm F)).property

end leftKanExtensions

end SSet
