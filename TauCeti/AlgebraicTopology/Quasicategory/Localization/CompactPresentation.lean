/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.CompactBounds

/-!
# Presentability of localizations at maps between compact objects

Suppose a localization admits a right adjoint. If its marking consists of
arrows between κ-compact objects then its right adjoint preserves κ-filtered
colimits, and the reflector preserves κ-compact objects. In particular the
target is κ-accessible if the source is. For a cocomplete source the target
is presentable. The marking itself need not be small.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

section

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)

include adj h

/-- A right adjoint to a localization at a small family of maps with
individually compact endpoints is accessible. -/
theorem isAccessibleFunctor_right_of_small [Small.{w} W]
    (hw : ∀ s ∈ W, (∃ κ₁ : Cardinal.{w}, IsCardinalCompact (C.obj.δ 1 s) κ₁) ∧
      ∃ κ₂ : Cardinal.{w}, IsCardinalCompact (C.obj.δ 0 s) κ₂)
    (μ : Cardinal.{w}) [SSet.HasCardinalFilteredColimits C.obj μ] :
    SSet.IsAccessibleFunctor.{w} G.hom :=
  (adj.isAccessibleFunctor_localObjects_iff h).1
    (HasCompactEndpoints.isAccessibleFunctor_of_small hw μ)

variable {κ : Cardinal.{w}} (hw : HasCompactEndpoints W κ)

include hw

/-- The right adjoint preserves filtered colimits at the given bound on
compactness of the marking. -/
theorem preservesCardinalFilteredColimits_right_of_compactEndpoints
    [SSet.HasCardinalFilteredColimits C.obj κ] :
    SSet.PreservesCardinalFilteredColimits G.hom κ :=
  (adj.preservesCardinalFilteredColimits_localObjects_iff h κ).1
    hw.preservesCardinalFilteredColimits

/-- The localization preserves κ-compact objects. -/
theorem isCardinalCompact_obj_of_compactEndpoints (x : C.obj _⦋0⦌) [IsCardinalCompact x κ] :
    IsCardinalCompact (F.hom.app _ x) κ := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  have : SSet.HasCardinalFilteredColimits C.obj κ := IsCardinalCompact.hasCardinalFilteredColimits x
  have := adj.hasCardinalFilteredColimits_of_isFullyFaithful_right κ
  have := adj.preservesCardinalFilteredColimits_right_of_compactEndpoints h hw
  exact adj.isCardinalCompact_obj x κ

/-- A localization with a right adjoint at arrows of κ-compact objects
preserves accessibility at that same cardinal. -/
theorem isCardinalAccessible_of_compactEndpoints [SSet.IsCardinalAccessible C.obj κ] :
    SSet.IsCardinalAccessible D.obj κ := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := adj.preservesCardinalFilteredColimits_right_of_compactEndpoints h hw
  exact adj.isCardinalAccessible_of_isFullyFaithful_right κ

end

variable {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)
  {κ : Cardinal.{w}} (hw : HasCompactEndpoints W κ)
  [SSet.IsCardinalAccessible C.obj κ] [SSet.HasColimitsOfSize.{w, u} C.obj]

include adj h hw

/-- The target of a reflective localization at maps between κ-compact
objects of a cocomplete κ-accessible quasicategory is presentable. -/
theorem isPresentable_of_compactEndpoints : SSet.IsPresentable.{w, u} D.obj := by
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := hw.preservesCardinalFilteredColimits
  exact adj.isPresentable_of_localObjects h κ

/-- The full subquasicategory of local objects is also presentable. -/
theorem isPresentable_localObjects_of_compactEndpoints :
    SSet.IsPresentable.{w, u} (localObjects W : SSet) := by
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := adj.preservesCardinalFilteredColimits_right_of_compactEndpoints h hw
  exact adj.isPresentable_localObjects h κ

end CategoryTheory.Bicategory.Adjunction
