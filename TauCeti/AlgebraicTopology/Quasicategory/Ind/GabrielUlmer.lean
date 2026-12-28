/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Ind.Model
public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Reconstruction
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer

/-!
# Ind completions of essentially small right exact quasicategories

Gabriel–Ulmer duality supplies a presentable Ind model. Any two realizations
are equivalent compatibly with their generating functors.
-/

public section

open CategoryTheory

universe w u

namespace SSet

open QCat

variable {κ : Cardinal.{w}}

namespace IndModel

variable {A : QCat.{u}} (I J : IndModel κ A)

/-- Change of realization, induced by the two identifications of compact objects. -/
noncomputable def equivalence : Bicategory.Equivalence I.category J.category :=
  have := I.accessible
  have := J.accessible
  indEquivalence (I.comparison.symm.trans J.comparison)

/-- Change of realization commutes with the generating functors up to isomorphism. -/
noncomputable def inclusionEquivalenceIso :
    I.inclusion ≫ (I.equivalence J).hom ≅ J.inclusion := by
  have := I.accessible
  have := J.accessible
  change (I.comparison.hom ≫ compactPartι I.category κ) ≫ (I.equivalence J).hom ≅ _
  erw [equivalence, indEquivalence_hom, Category.assoc, compactPartι_indMap]
  change I.comparison.hom ≫ (I.comparison.inv ≫ J.comparison.hom) ≫ _ ≅ _
  erw [Category.assoc, ← Category.assoc I.comparison.hom]
  exact Bicategory.whiskerRightIso I.comparison.unit.symm J.inclusion ≪≫
    Bicategory.leftUnitor _

end IndModel

namespace IsRexObject

variable {A : QCat.{w + 1}} (hA : IsRexObject κ A) (hκ : κ.IsRegular)

include hA hκ in
/-- A presentable realization of the Ind completion exists. -/
theorem exists_indModel :
    ∃ I : IndModel κ A, HasColimitsOfSize.{w, w + 1} I.category.obj := by
  obtain ⟨D, hD, f, hf⟩ := hA.exists_isCategoricalEquivalence_compactPart hκ
  obtain ⟨e, _⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  exact ⟨⟨D, hD.1, e⟩, hD.2⟩

/-- A choice of Ind completion with its compact comparison. -/
noncomputable def indModel : IndModel κ A := (hA.exists_indModel hκ).choose

theorem isPresentable_indModel : IsPresentable.{w, w + 1} (hA.indModel hκ).category.obj where
  exists_cardinal := ⟨κ, (hA.indModel hκ).accessible⟩
  toHasColimitsOfSize := (hA.exists_indModel hκ).choose_spec

end IsRexObject

end SSet
