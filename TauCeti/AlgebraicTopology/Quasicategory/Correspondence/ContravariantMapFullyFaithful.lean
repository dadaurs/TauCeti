/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMap
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Full faithfulness for correspondences with invertible right leg

The canonical functor from the opposite is bijective on vertices for
every geometric setup. For the minimal setup the computation of its map
on two-sided mapping spaces implies full faithfulness in the sense of
the right mapping spaces and the Kan–Quillen model structure.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

theorem bijective_contravariant_obj (hE : IsGeometricSetup C E) :
    Function.Bijective ((contravariant hE).app (op ⦋0⦌)) := by
  constructor
  · intro x y h
    apply opObjEquiv.injective
    rw [← obj_contravariant hE x, ← obj_contravariant hE y, h]
  · intro s
    refine ⟨opObjEquiv.symm (obj s), obj_injective ?_⟩
    rw [obj_contravariant, Equiv.apply_symm_apply]

/-- The comparison of right mapping spaces is an intrinsic weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_rightMappingSpace_map_contravariant (x y : C.op _⦋0⦌) :
    IsWeakHomotopyEquivalence
      (rightMappingSpace.map x y (contravariant isGeometricSetup_core)) := by
  have := quasicategory (isGeometricSetup_core (C := C))
  let f := contravariant (isGeometricSetup_core (C := C))
  have := isWeakHomotopyEquivalence_mappingSpace_map_contravariant x y
  have h : IsWeakHomotopyEquivalence (rightMappingSpace.map x y f ≫
      rightMappingSpace.toMappingSpace (f.app _ x) (f.app _ y)) := by
    rw [← rightMappingSpace.toMappingSpace_comp_map]
    unfold f
    infer_instance
  exact IsWeakHomotopyEquivalence.of_postcomp (rightMappingSpace.map x y f)
    (rightMappingSpace.toMappingSpace (f.app _ x) (f.app _ y))

/-- Full faithfulness of the canonical functor into correspondences with
invertible right legs, for every quasicategory. -/
theorem isFullyFaithful_contravariant :
    IsFullyFaithful (contravariant (isGeometricSetup_core (C := C))) := by
  refine ⟨fun x y ↦ ?_⟩
  have := isWeakHomotopyEquivalence_rightMappingSpace_map_contravariant x y
  exact modelCategoryQuillen.weakEquivalence_of_isWeakHomotopyEquivalence _

end SSet.corr
