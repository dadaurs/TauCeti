/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable

/-!
# Presentations of presentable quasicategories

A presentation records a regular cardinal and a small collection of compact generators.
The full subcategory on the generators has small object type and small mapping spaces.
The presentation describes the compact objects at the chosen cardinal by retracts.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

/-- A presentable quasicategory with a chosen accessibility cardinal and a small family
of compact generators. -/
structure PresentableData where
  /-- The ambient quasicategory. -/
  category : QCat.{u}
  /-- The accessibility cardinal. -/
  κ : Cardinal.{w}
  /-- The cardinal is infinite and regular. -/
  regular : κ.IsRegular
  /-- Smallness of the mapping spaces. -/
  locallySmall : IsLocallySmall.{w} category.obj
  /-- Small diagrams admit colimits. -/
  colimits : ∀ {K : SSet.{u}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ category.obj),
    ∃ c, coslice.IsColimit p c
  /-- Vertices spanning the generating subcategory. -/
  generators : Set (category.obj _⦋0⦌)
  /-- The generating family is small. -/
  small : Small.{w} generators
  /-- The generators are compact at the indicated cardinal. -/
  compact : ∀ y ∈ generators, IsCardinalCompact y κ
  /-- Every object is a small filtered colimit of the indicated kind. -/
  generates : GeneratesUnderCardinalFilteredColimits generators κ

namespace PresentableData

variable (D : PresentableData.{w, u})

theorem isCardinalAccessible : IsCardinalAccessible D.category.obj D.κ where
  isRegular := D.regular
  isLocallySmall := D.locallySmall
  hasCardinalFilteredColimits := ⟨fun _ _ _ p ↦ D.colimits p⟩
  exists_generators := ⟨_, D.small, D.compact, D.generates⟩

instance (D : PresentableData.{w, max w u}) : IsPresentable.{w, u} D.category.obj where
  exists_cardinal := ⟨_, D.isCardinalAccessible⟩
  exists_isColimit K p := by
    have : Small.{w} (Σ n : ℕ, uliftFunctor.{u}.obj K _⦋n⦌) := by
      change Small.{w} (Σ n : ℕ, ULift.{u} (K _⦋n⦌))
      infer_instance
    exact D.colimits p

/-- A presentable quasicategory admits a presentation. -/
theorem exists_of_isPresentable (C : QCat.{max w u}) [IsPresentable.{w, u} C.obj] :
    ∃ D : PresentableData.{w, max w u}, D.category = C := by
  obtain ⟨κ, hκ⟩ := IsAccessible.exists_cardinal.{w} (C := C.obj)
  obtain ⟨S, hS, hc, hg⟩ := hκ.exists_generators
  exact ⟨⟨C, κ, hκ.isRegular, hκ.isLocallySmall,
    fun p ↦ HasColimitsOfSize.exists_isColimit_of_small.{w, u} p, S, hS, hc, hg⟩, rfl⟩

/-- The full generating subcategory, with its actual mapping spaces. -/
abbrev generatingSubcategory : D.category.obj.Subcomplex :=
  D.category.obj.fullEnhancedSubcategory (· ∈ D.generators)

instance : Small.{w} ((D.generatingSubcategory : SSet) _⦋0⦌) :=
  have := D.small
  small_of_injective (fullEnhancedSubcategory.verticesEquiv (· ∈ D.generators)).injective

instance : IsLocallySmall.{w} (D.generatingSubcategory : SSet) :=
  have := D.locallySmall
  isLocallySmall_fullEnhancedSubcategory _ _

/-- Compact objects are precisely retracts of generators in the homotopy category. -/
theorem isCardinalCompact_iff (x : D.category.obj _⦋0⦌) :
    IsCardinalCompact x D.κ ↔ ∃ y ∈ D.generators,
      Nonempty (Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y)) :=
  D.generates.isCardinalCompact_iff D.compact x

/-- A presentation exists exactly for the presentable quasicategories, with the indexing
universe `w` specified independently of the ambient universe. -/
theorem exists_iff (C : QCat.{max w u}) :
    (∃ D : PresentableData.{w, max w u}, D.category = C) ↔ IsPresentable.{w, u} C.obj :=
  ⟨by rintro ⟨D, rfl⟩; infer_instance, fun _ ↦ exists_of_isPresentable C⟩

end PresentableData

end SSet
