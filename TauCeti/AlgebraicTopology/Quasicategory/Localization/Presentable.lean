/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Reflector
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Reflection
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation

/-!
# Presentability of reflective localizations

The inclusion of the local subquasicategory preserves exactly the same
cardinal-filtered colimits as the original right adjoint. This allows the
presentability criterion to be applied in either presentation.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace SSet.QCat

/-- Invariance of cardinal-filtered colimit preservation under invertible
2-cells of quasicategories. -/
theorem preservesCardinalFilteredColimits_iff_of_iso {C D : QCat.{u}} {f g : C ⟶ D}
    (i : f ≅ g) (κ : Cardinal.{w}) :
    PreservesCardinalFilteredColimits f.hom κ ↔ PreservesCardinalFilteredColimits g.hom κ := by
  obtain ⟨H, h⟩ := Homotopy.homotopyClass₂_surjective i.hom
  have hi : IsIso H.homotopyClass₂ := h.symm ▸ i.isIso_hom
  exact preservesCardinalFilteredColimits_iff_of_pointwiseEquivalence H
    (H.isIso_homotopyClass₂_iff_forall.1 hi) κ

end SSet.QCat

namespace CategoryTheory.Bicategory.Adjunction

open SSet.QCat

section

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)

include adj h

/-- The inclusion preserves the same cardinal-filtered colimits as the
right adjoint to the given localization. -/
theorem preservesCardinalFilteredColimits_localObjects_iff (κ : Cardinal.{w}) :
    SSet.PreservesCardinalFilteredColimits (localObjects W).ι κ ↔
      SSet.PreservesCardinalFilteredColimits G.hom κ := by
  constructor
  · intro hi
    rw [← adj.localLift_localIncl h]
    have := (adj.localLiftAdjunction h).leftAdjoint_preservesCardinalFilteredColimits κ
    exact SSet.PreservesCardinalFilteredColimits.comp (adj.localLift h).hom (localObjects W).ι
  · intro hg
    apply (preservesCardinalFilteredColimits_iff_of_iso (adj.localInclIso h) κ).2
    have ha := (adj.localEquivalence h).adj.leftAdjoint_preservesCardinalFilteredColimits κ
    rw [adj.localEquivalence_hom h] at ha
    exact SSet.PreservesCardinalFilteredColimits.comp (localIncl W ≫ F).hom G.hom

/-- An accessible right adjoint to a localization gives an accessible
inclusion of its local objects, and conversely. -/
theorem isAccessibleFunctor_localObjects_iff :
    SSet.IsAccessibleFunctor.{w} (localObjects W).ι ↔ SSet.IsAccessibleFunctor.{w} G.hom := by
  constructor
  · intro hi
    obtain ⟨κ, hκ, hk⟩ := hi.exists_cardinal
    exact ⟨κ, hκ, (adj.preservesCardinalFilteredColimits_localObjects_iff h κ).1 hk⟩
  · intro hg
    obtain ⟨κ, hκ, hk⟩ := hg.exists_cardinal
    exact ⟨κ, hκ, (adj.preservesCardinalFilteredColimits_localObjects_iff h κ).2 hk⟩

end

variable {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)
  (κ : Cardinal.{w}) [SSet.HasColimitsOfSize.{w, u} C.obj] [SSet.IsCardinalAccessible C.obj κ]

include adj h

/-- Presentability of the full subquasicategory of local objects at a
common accessibility cardinal. -/
theorem isPresentable_localObjects [SSet.PreservesCardinalFilteredColimits G.hom κ] :
    SSet.IsPresentable.{w, u} (localObjects W : SSet) := by
  have : SSet.PreservesCardinalFilteredColimits (localIncl (C := C) W).hom κ :=
    (adj.preservesCardinalFilteredColimits_localObjects_iff h κ).2 inferInstance
  have : SSet.IsFullyFaithful (localIncl (C := C) W).hom :=
    inferInstanceAs (SSet.IsFullyFaithful (localObjects W).ι)
  exact (adj.localAdjunction h).isPresentable_of_isFullyFaithful_right κ

/-- Presentability of the given localization target if the inclusion of its
local objects preserves the specified filtered colimits. -/
theorem isPresentable_of_localObjects
    [SSet.PreservesCardinalFilteredColimits (localObjects W).ι κ] :
    SSet.IsPresentable.{w, u} D.obj := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  have := (adj.preservesCardinalFilteredColimits_localObjects_iff h κ).1 inferInstance
  exact adj.isPresentable_of_isFullyFaithful_right κ

end CategoryTheory.Bicategory.Adjunction
