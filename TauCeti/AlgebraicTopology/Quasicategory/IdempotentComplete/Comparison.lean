/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Representatives
public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.RetractClosure
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Equivalences between nested full subcategories

If two vertex predicates are nested and each vertex of the larger one is
equivalent to a vertex of the smaller one, the inclusion is a categorical
equivalence. This applies to the inclusion of an idempotent complete full
subcategory into its retract closure.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.QCat

variable {X : SSet.{u}} [Quasicategory X] {P Q : X _⦋0⦌ → Prop}

/-- An inclusion of full subcategories is a categorical equivalence if it meets
every equivalence class. Neither predicate needs to be closed under equivalences. -/
theorem isCategoricalEquivalence_of_full_inclusion (h : P ≤ Q)
    (he : ∀ x, Q x → ∃ y, P y ∧ Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    IsCategoricalEquivalence (X := ⟨X.fullEnhancedSubcategory P, inferInstance⟩)
      (Y := ⟨X.fullEnhancedSubcategory Q, inferInstance⟩)
      (ObjectProperty.homMk (fullEnhancedSubcategory.map (𝟙 X) (P := P) (Q := Q) h)) := by
  let A : QCat.{u} := ⟨X.fullEnhancedSubcategory P, inferInstance⟩
  let B : QCat.{u} := ⟨X.fullEnhancedSubcategory Q, inferInstance⟩
  let C : QCat.{u} := ⟨X, inferInstance⟩
  let i : A ⟶ C := ObjectProperty.homMk (X.fullEnhancedSubcategory P).ι
  let j : B ⟶ C := ObjectProperty.homMk (X.fullEnhancedSubcategory Q).ι
  let f : A ⟶ B := ObjectProperty.homMk (fullEnhancedSubcategory.map (𝟙 X) h)
  have hf : f ≫ j = i := by
    ext1
    exact (fullEnhancedSubcategory.map_ι (P := P) (Q := Q) (𝟙 X) h).trans (Category.comp_id _)
  have hv (x : B.obj _⦋0⦌) : ∃ y, P y ∧ ∃ e : Edge (j.hom.app _ x) y, e.IsEquivalence := by
    obtain ⟨y, hy, e⟩ := he x.val ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)
    exact ⟨y, hy, HomotopyCategory.nonempty_iso_mk_iff.1 e⟩
  choose v hP hv' using hv
  obtain ⟨g, hg, α, hα⟩ := exists_isEquivalence_of_vertices j.hom v hv'
  have hPg : Subcomplex.range g ≤ X.fullEnhancedSubcategory P :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ (hg x).symm ▸ hP x
  let r : B ⟶ A := ObjectProperty.homMk (Subcomplex.lift g hPg)
  have hr : r ≫ i = ObjectProperty.homMk g := by
    ext1
    exact Subcomplex.lift_ι g hPg
  obtain ⟨η⟩ : Nonempty (j ≅ r ≫ i) := by
    rw [hr]
    exact nonempty_iso_of_isEquivalence (α := α) hα
  have h₀ : 𝟙 A ≫ i = f ≫ j := hf.symm
  have h₁ : (r ≫ f) ≫ j = r ≫ i := congrArg (r ≫ ·) hf
  obtain ⟨u⟩ := nonempty_iso_of_comp_fullEnhancedSubcategory_ι (u := 𝟙 A) (v := f ≫ r)
    (eqToIso h₀ ≪≫ Bicategory.whiskerLeftIso f η)
  obtain ⟨c⟩ := nonempty_iso_of_comp_fullEnhancedSubcategory_ι (u := r ≫ f) (v := 𝟙 B)
    (eqToIso h₁ ≪≫ η.symm)
  exact (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit u c, rfl⟩

/-- The inclusion of an idempotent complete full subcategory into its retract
closure is a categorical equivalence. -/
theorem isCategoricalEquivalence_retractClosure (P : X _⦋0⦌ → Prop)
    [IsIdempotentComplete (X.fullEnhancedSubcategory P : SSet)] :
    IsCategoricalEquivalence (X := ⟨X.fullEnhancedSubcategory P, inferInstance⟩)
      (Y := ⟨X.fullEnhancedSubcategory (retractClosure P), inferInstance⟩)
      (ObjectProperty.homMk (fullEnhancedSubcategory.map (𝟙 X) (P := P)
        (Q := retractClosure P) (le_retractClosure P))) :=
  isCategoricalEquivalence_of_full_inclusion (le_retractClosure P)
    fun x hx ↦ (retractClosure_iff_exists_iso x).1 hx

end SSet.QCat
