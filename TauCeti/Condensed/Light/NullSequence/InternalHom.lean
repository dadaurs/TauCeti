/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.AB
public import TauCeti.Condensed.Light.NullSequence.Basic
public import TauCeti.Condensed.Light.Monoidal

import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Limits.Preserves.FilteredCoproducts
import TauCeti.CategoryTheory.Presentable.AdjointFunctorTheorems
import TauCeti.Condensed.Light.Colimits
import TauCeti.Condensed.Light.Solid.Reflection

/-!
# Internal Hom out of the null-sequence module preserves colimits

The free light condensed modules on light profinite sets detect isomorphisms and are finitely
presentable. The tensor product of such a module with the null-sequence module `nullSeq R` is
again finitely presentable. Hence internal Hom out of `nullSeq R` preserves filtered colimits. As
it is additive, it also preserves coproducts.

## Main results

* `LightCondMod.isDetecting_free`: the free modules on light profinite sets detect isomorphisms.
* `TauCeti.preservesFilteredColimits_ihom_nullSeq` and
  `TauCeti.preservesColimitsOfShape_discrete_ihom_nullSeq`: internal Hom out of the null-sequence
  module preserves filtered colimits and coproducts.
-/

public section

universe u

open CategoryTheory Limits LightCondensed MonoidalCategory

namespace LightCondMod

/-- The free light condensed modules on light profinite sets detect isomorphisms. -/
theorem isDetecting_free (R : Type u) [Ring R] :
    (ObjectProperty.ofObj fun S : LightProfinite.{u} ↦
      (free R).obj S.toCondensed).IsDetecting := by
  intro X Y f h
  have (S : LightProfinite.{u}ᵒᵖ) : IsIso (f.hom.app S) := by
    rw [ConcreteCategory.isIso_iff_bijective, Function.bijective_iff_existsUnique]
    intro y
    obtain ⟨g, hg, hu⟩ := h _ ⟨S.unop⟩ (S.unop.freeModuleHomEquiv.symm y)
    refine ⟨S.unop.freeModuleHomEquiv g, ?_, fun x hx ↦ ?_⟩
    · dsimp only
      rw [← LightProfinite.freeModuleHomEquiv_postcomp, hg, AddEquiv.apply_symm_apply]
    · rw [← hu (S.unop.freeModuleHomEquiv.symm x), AddEquiv.apply_symm_apply]
      apply S.unop.freeModuleHomEquiv.injective
      rw [LightProfinite.freeModuleHomEquiv_postcomp, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply]
      exact hx
  have : IsIso ((sheafToPresheaf _ _).map f) := NatIso.isIso_of_isIso_app f.hom
  exact isIso_of_reflects_iso f (sheafToPresheaf _ _)

end LightCondMod

namespace TauCeti

variable (R : Type u) [CommRing R]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Internal Hom out of the null-sequence module preserves filtered colimits. -/
instance preservesFilteredColimits_ihom_nullSeq :
    PreservesFilteredColimitsOfSize.{u, u} (ihom (nullSeq R)) := by
  have : HasColimitsOfSize.{u, u} (LightCondMod R) :=
    IsGrothendieckAbelian.hasColimits (LightCondMod R)
  have : HasCardinalFilteredColimits.{u} (LightCondMod.{u} R) Cardinal.aleph0.{u} :=
    ⟨fun J _ _ ↦ inferInstance⟩
  rw [← Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  refine (ihom.adjunction (nullSeq R)).isCardinalAccessible_of_isDetecting _
    (LightCondMod.isDetecting_free R) ?_ ?_
  · rintro _ ⟨S⟩
    exact LightProfinite.isFinitelyPresentable_free R S
  · rintro _ ⟨S⟩
    exact isFinitelyPresentable_nullSeq_tensor_free R S

/-- Internal Hom out of the null-sequence module preserves coproducts. -/
instance preservesColimitsOfShape_discrete_ihom_nullSeq (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (ihom (nullSeq R)) := by
  have : HasColimitsOfSize.{u, u} (LightCondMod R) :=
    IsGrothendieckAbelian.hasColimits (LightCondMod R)
  have : (ihom (nullSeq R)).Additive := inferInstance
  exact preservesColimitsOfShape_discrete_of_finset _

end TauCeti
