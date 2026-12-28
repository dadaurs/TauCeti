/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMap
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapNestedSpace

/-!
# The contravariant mapping spaces for all geometric setups

For any geometric setup, the contravariant functor on mapping spaces
takes values in the full subspace of spans with invertible right leg.
It is a homotopy equivalence onto this subspace.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  (hE : IsGeometricSetup C E) (x y : C.op _⦋0⦌)

/-- The map on mapping spaces with target restricted to spans whose
right leg is invertible. -/
noncomputable def contravariantMappingSpace :
    (C.op.mappingSpace x y : SSet) ⟶
      (rightLegSpace (C.core.obj (op ⦋1⦌)) ((contravariant hE).app _ x)
        ((contravariant hE).app _ y) : SSet) :=
  mappingSpace.map x y (contravariant isGeometricSetup_core) ≫
    (rightLegSpaceIso isGeometricSetup_core hE.core_obj_subset _ _).hom

@[reassoc (attr := simp)]
lemma contravariantMappingSpace_comp :
    contravariantMappingSpace hE x y ≫ (rightLegSpace _ _ _).ι =
      mappingSpace.map x y (contravariant hE) := by
  erw [contravariantMappingSpace, Category.assoc, rightLegSpaceIso_hom_comp,
    ← mappingSpace.map_comp]
  rfl

/-- Every higher homotopy between spans with invertible right leg is
accounted for by the mapping space of the opposite quasicategory. -/
instance isWeakHomotopyEquivalence_contravariantMappingSpace :
    IsWeakHomotopyEquivalence (contravariantMappingSpace hE x y) := by
  have := isWeakHomotopyEquivalence_mappingSpace_map_contravariant x y
  let q := contravariant (isGeometricSetup_core (C := C))
  let e := rightLegSpaceIso isGeometricSetup_core hE.core_obj_subset (q.app _ x) (q.app _ y)
  change IsWeakHomotopyEquivalence (mappingSpace.map x y q ≫ e.hom)
  unfold e q
  infer_instance

theorem exists_contravariantMappingSpace_inverse :
    let p := contravariantMappingSpace hE x y
    ∃ r, Nonempty (Homotopy (p ≫ r) (𝟙 _)) ∧ Nonempty (Homotopy (r ≫ p) (𝟙 _)) := by
  let q := contravariant (isGeometricSetup_core (C := C))
  let e := rightLegSpaceIso isGeometricSetup_core hE.core_obj_subset (q.app _ x) (q.app _ y)
  obtain ⟨r, ⟨a⟩, ⟨b⟩⟩ := exists_mappingSpace_map_contravariant_inverse x y
  change ∃ r, Nonempty (Homotopy ((mappingSpace.map x y q ≫ e.hom) ≫ r) (𝟙 _)) ∧
    Nonempty (Homotopy (r ≫ mappingSpace.map x y q ≫ e.hom) (𝟙 _))
  refine ⟨e.inv ≫ r, ?_, ?_⟩
  · rw [Category.assoc, e.hom_inv_id_assoc]
    exact ⟨a⟩
  · have h := (b.precomp e.inv).postcomp e.hom
    simp only [Category.assoc, Category.comp_id, e.inv_hom_id] at h
    rw [Category.assoc]
    exact ⟨h⟩

end SSet.corr
