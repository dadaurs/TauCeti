/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice

/-!
# Limits in coslices

Let `C` be a quasicategory with limits of size `w`. For every diagram `p : K ⟶ C` the coslice
`C_{p/}` has limits of size `w`, and the projection to `C` preserves them. This is the dual of the
corresponding statement for colimits in slices.

## Main results

* `SSet.coslice.hasLimitsOfSize`: coslices have the small limits that `C` has.
* `SSet.coslice.preservesLimitsOfSize_π`: the projection of a coslice preserves small limits.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.13.8.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet.coslice

variable {C K : SSet.{max w u}}

/-- The coslice `C_{p/}` has all limits of size `w` if `C` does. -/
instance hasLimitsOfSize [HasLimitsOfSize.{w, u} C] (p : K ⟶ C) :
    HasLimitsOfSize.{w, u} (coslice p) := by
  have : HasColimitsOfSize.{w, u} C.op := hasColimitsOfSize_op_iff.2 ‹_›
  have : HasLimitsOfSize.{w, u} (slice (opFunctor.map p)).op :=
    hasLimitsOfSize_op_iff.2 inferInstance
  exact .of_iso (opSliceIso p).symm

/-- The projection `C_{p/} ⟶ C` preserves all limits of size `w` if `C` has them. -/
instance preservesLimitsOfSize_π [C.Quasicategory] [HasLimitsOfSize.{w, u} C] (p : K ⟶ C) :
    PreservesLimitsOfSize.{w, u} (π p) := by
  have : HasColimitsOfSize.{w, u} C.op := hasColimitsOfSize_op_iff.2 ‹_›
  have : PreservesLimitsOfSize.{w, u} (opFunctor.map (slice.π (opFunctor.map p))) :=
    (preservesLimitsOfSize_op_iff _).2 inferInstance
  have h : π p = (opSliceIso p).hom ≫ opFunctor.map (slice.π (opFunctor.map p)) ≫
      opFunctorCompOpFunctorIso.hom.app C := by
    rw [← opSliceIso_inv_comp_π, Iso.hom_inv_id_assoc]
  rw [h]
  infer_instance

end SSet.coslice
