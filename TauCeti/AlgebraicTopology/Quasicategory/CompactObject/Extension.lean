/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Restriction
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density

/-!
# Extension of functors from the compact objects

Let `C` be a `κ`-accessible quasicategory with full subcategory `C^κ` of `κ`-compact objects, and
let `D` be a quasicategory with `κ`-filtered colimits. Restriction to `C^κ` is a trivial fibration
from the full subcategory of `Fun(C, D)` on the functors that preserve `κ`-filtered colimits to
`Fun(C^κ, D)` (`SSet.IsCardinalAccessible.rlp_restrictCompactObjects`). Thus `C` is obtained from
`C^κ` by freely adjoining `κ`-filtered colimits: `C ≃ Ind_κ(C^κ)`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.3.5.11.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed MorphismProperty Opposite Simplicial

universe w u

namespace SSet

variable (C D : SSet.{u}) (κ : Cardinal.{w})

/-- The full subcategory of `Fun(C, D)` on the functors that preserve small `κ`-filtered
colimits. -/
def cardinalFilteredColimitFunctors : ((ihom C).obj D).Subcomplex :=
  ((ihom C).obj D).fullEnhancedSubcategory fun G ↦
    PreservesCardinalFilteredColimits (ihomObj₀Equiv C D G) κ

/-- The full-subcategory presentation of `SSet.cardinalFilteredColimitFunctors`. -/
lemma cardinalFilteredColimitFunctors_def : cardinalFilteredColimitFunctors C D κ =
    ((ihom C).obj D).fullEnhancedSubcategory fun G ↦
      PreservesCardinalFilteredColimits (ihomObj₀Equiv C D G) κ :=
  (rfl)

variable {C D κ} in
/-- A functor lies in `cardinalFilteredColimitFunctors C D κ` exactly when it preserves `κ`-filtered
colimits. -/
@[simp]
lemma mem_cardinalFilteredColimitFunctors_iff {G : C ⟶ D} :
    (ihomObj₀Equiv C D).symm G ∈ (cardinalFilteredColimitFunctors C D κ).obj (op ⦋0⦌) ↔
      PreservesCardinalFilteredColimits G κ := by
  rw [cardinalFilteredColimitFunctors_def, mem_fullEnhancedSubcategory_obj_zero_iff,
    Equiv.apply_symm_apply]

/-- The functors to a quasicategory that preserve `κ`-filtered colimits form a quasicategory. -/
instance [Quasicategory D] : Quasicategory (cardinalFilteredColimitFunctors C D κ : SSet) := by
  rw [cardinalFilteredColimitFunctors_def]
  infer_instance

/-- Restriction to the `κ`-compact objects of the functors that preserve `κ`-filtered colimits. -/
noncomputable def restrictCompactObjects :
    (cardinalFilteredColimitFunctors C D κ : SSet) ⟶ (ihom (C.compactObjects κ : SSet)).obj D :=
  (cardinalFilteredColimitFunctors C D κ).ι ≫ (pre (C.compactObjects κ).ι).app D

/-- The definition of `SSet.restrictCompactObjects`. -/
lemma restrictCompactObjects_def : restrictCompactObjects C D κ =
    (cardinalFilteredColimitFunctors C D κ).ι ≫ (pre (C.compactObjects κ).ι).app D :=
  (rfl)

namespace IsCardinalAccessible

variable [Quasicategory C] [Quasicategory D] [IsCardinalAccessible C κ]
  [HasCardinalFilteredColimits D κ]

/-- The functors from a `κ`-accessible quasicategory that preserve `κ`-filtered colimits are the
left Kan extensions from the `κ`-compact objects. -/
theorem cardinalFilteredColimitFunctors_eq :
    cardinalFilteredColimitFunctors C D κ = leftKanExtensions D (C.compactObjects κ).ι := by
  rw [cardinalFilteredColimitFunctors_def, leftKanExtensions_def]
  congr 1
  ext G
  exact preservesCardinalFilteredColimits_iff

/-- **The universal property of `C ≃ Ind_κ(C^κ)`.** Let `C` be a `κ`-accessible quasicategory and
`D` a quasicategory with `κ`-filtered colimits. Restriction to the `κ`-compact objects is a trivial
fibration from the quasicategory of functors `C ⟶ D` that preserve `κ`-filtered colimits to
`Fun(C^κ, D)`. -/
theorem rlp_restrictCompactObjects :
    (monomorphisms SSet.{u}).rlp (restrictCompactObjects C D κ) := by
  have htop : leftKanExtendable D (C.compactObjects κ).ι = ⊤ := by
    rw [leftKanExtendable_def]
    exact top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun F _ x ↦
      exists_isColimit_leftComma _ x)
  have : IsIso (leftKanExtendable D (C.compactObjects κ).ι).ι := by
    rw [htop]
    infer_instance
  have h : (monomorphisms SSet.{u}).rlp
      (leftKanExtensions.restriction D (C.compactObjects κ).ι) := by
    rw [compactObjects_eq]
    exact leftKanExtensions.rlp_restriction _ _
  rw [restrictCompactObjects_def, cardinalFilteredColimitFunctors_eq,
    ← leftKanExtensions.restriction_ι]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 h

end IsCardinalAccessible

end SSet
