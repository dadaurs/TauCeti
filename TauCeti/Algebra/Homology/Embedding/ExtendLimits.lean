/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Extension by zero preserves limits

The comparison is degreewise. Inside the image of the embedding the
extended diagram evaluates to the original diagram at the corresponding
index. Outside the image every object evaluates to a zero object.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {J : Type*} [Category* J] [HasLimitsOfShape J C]

/-- Extension by zero preserves every shape of limit available in the coefficient category. -/
instance : PreservesLimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun i' ↦ by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · exact Functor.preservesLimitsOfShape_of_isZero _
        (Functor.isZero _ fun K ↦ K.isZero_extend_X e i' fun i h ↦ hi' ⟨i, h⟩) _

end ComplexShape.Embedding
