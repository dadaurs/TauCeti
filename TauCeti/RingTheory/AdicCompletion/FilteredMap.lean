/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Filtered
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Naturality of completion along an extended ideal

The comparison of module completion with algebra completion carries the map
induced by the underlying linear map to the induced algebra homomorphism.
-/

public section

namespace Ideal

open AdicCompletion

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (I : Ideal R)

/-- The comparison with the extended-ideal completion is natural for algebra maps. -/
theorem extendedIdealCompletionMap_equiv (f : A →ₐ[R] B) (x : AdicCompletion I A) :
    I.extendedIdealCompletionMap f (I.extendedIdealCompletionEquiv x) =
      I.extendedIdealCompletionEquiv (AdicCompletion.map I f.toLinearMap x) := by
  apply extendedIdealCompletion_ext I
  intro k
  rw [extendedIdealCompletionProjection_extendedIdealCompletionMap,
    extendedIdealCompletionProjection_extendedIdealCompletionEquiv,
    extendedIdealCompletionProjection_extendedIdealCompletionEquiv, eval_apply, eval_apply,
    map_val_apply]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (k + 1))
  rw [← ha, LinearMap.reduceModIdeal_apply, extendedIdealQuotientEquiv_mk,
    extendedIdealQuotientEquiv_mk]
  rfl

/-- In module coordinates, a completed algebra map is the completed linear map. -/
theorem extendedIdealCompletionEquiv_symm_map (f : A →ₐ[R] B)
    (x : I.extendedIdealCompletion A) :
    I.extendedIdealCompletionEquiv.symm (I.extendedIdealCompletionMap f x) =
      AdicCompletion.map I f.toLinearMap (I.extendedIdealCompletionEquiv.symm x) := by
  apply I.extendedIdealCompletionEquiv.injective
  rw [LinearEquiv.apply_symm_apply, ← extendedIdealCompletionMap_equiv,
    LinearEquiv.apply_symm_apply]

end Ideal
