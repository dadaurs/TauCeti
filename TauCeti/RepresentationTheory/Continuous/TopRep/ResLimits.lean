/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Limits

/-!
# Restriction of topological representations preserves limits

Restriction leaves the underlying topological modules unchanged. Forgetting
the group action preserves and reflects limits of small diagrams.
-/

public section

open CategoryTheory Limits

namespace TopRep

universe u v v' w t₁ t₂

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] {H : Type v'} [Group H] (φ : H →* G)

instance resFunctor_preservesLimitsOfSize [UnivLE.{t₂, w}] :
    PreservesLimitsOfSize.{t₁, t₂} (resFunctor φ : TopRep.{w} R G ⥤ TopRep.{w} R H) where
  preservesLimitsOfShape {J} _ := by
    let U : TopRep.{w} R H ⥤ TopModuleCat.{w} R :=
      toActionTopModFunc ⋙ Action.forget (TopModuleCat.{w} R) H
    let V : TopRep.{w} R G ⥤ TopModuleCat.{w} R :=
      toActionTopModFunc ⋙ Action.forget (TopModuleCat.{w} R) G
    let : HasLimitsOfSize.{t₁, t₂} (ModuleCat.{w} R) := ModuleCat.hasLimitsOfSize
    let : ReflectsLimitsOfShape J U := inferInstance
    have : PreservesLimitsOfShape J (resFunctor φ ⋙ U) :=
      inferInstanceAs (PreservesLimitsOfShape J V)
    exact preservesLimitsOfShape_of_reflects_of_preserves _ U

end TopRep
