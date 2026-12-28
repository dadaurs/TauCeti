/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapComponents
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapNestedSpace
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Homotopy

/-!
# Mapping components determined by either leg

Changing a correspondence by a homotopy amounts to changing its apex
by an equivalence over the two endpoints. Membership of either leg
in a geometric setup is therefore a condition on connected components.
The restricted mapping spaces include by Kan fibrations.
-/

public section

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra

namespace SSet.corr

open HomotopyCategory modelCategoryQuillen

variable {C : SSet.{u}} [Quasicategory C] {E F : Set (C _⦋1⦌)}
  (hE : IsGeometricSetup C E) (hF : IsGeometricSetup C F)
  {x y : (corr C E) _⦋0⦌}

include hE hF

/-- Homotopic correspondences preserve any given admissibility
condition on either leg. -/
theorem leg_mem_of_homMk_eq (f g : (corr C E).Edge x y) (h : homMk f = homMk g) :
    (fstLeg f.edge ∈ F → fstLeg g.edge ∈ F) ∧
    (sndLeg f.edge ∈ F → sndLeg g.edge ∈ F) := by
  have := quasicategory hE
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff f (Edge.id y) g).mp
    (by rw [homMk_id, Category.comp_id, h])
  obtain ⟨e, he, hl, hr⟩ := exists_equivalence_of_homotopyL t
  obtain ⟨l⟩ := (homMk_comp_homMk_eq_iff _ _ _).mp hl
  obtain ⟨r⟩ := (homMk_comp_homMk_eq_iff _ _ _).mp hr
  have hm := hF.mem_of_isEquivalence _ he
  exact ⟨hF.mem_of_compStruct l hm, hF.mem_of_compStruct r hm⟩

theorem leg_mem_iff_of_π₀_mk_eq {a b : ((corr C E).mappingSpace x y : SSet) _⦋0⦌}
    (e : π₀.mk a = π₀.mk b) :
    (fstLeg (mappingSpace.obj₀Equiv a).edge ∈ F ↔ fstLeg (mappingSpace.obj₀Equiv b).edge ∈ F) ∧
    (sndLeg (mappingSpace.obj₀Equiv a).edge ∈ F ↔ sndLeg (mappingSpace.obj₀Equiv b).edge ∈ F) := by
  have := quasicategory hE
  have eq := congrArg (mappingSpace.π₀Equiv x y) e
  rw [mappingSpace.π₀Equiv_mk, mappingSpace.π₀Equiv_mk] at eq
  have hab := leg_mem_of_homMk_eq hE hF _ _ eq
  have hba := leg_mem_of_homMk_eq hE hF _ _ eq.symm
  exact ⟨⟨hab.1, hba.1⟩, ⟨hab.2, hba.2⟩⟩

variable (x y)

/-- The full subspace on a specified class of left legs is a union of components. -/
theorem fibration_fstLeg_ι :
    Fibration (mappingSpace.onEdges x y (fstLeg ⁻¹' F)).ι := by
  have := quasicategory hE
  exact mappingSpace.fibration_onEdges_ι _ _ _ fun f g e ↦ (leg_mem_of_homMk_eq hE hF f g e).1

/-- The full subspace on a specified class of right legs is a union of components. -/
theorem fibration_rightLegSpace_ι :
    Fibration (rightLegSpace F x y).ι := by
  have := quasicategory hE
  exact mappingSpace.fibration_onEdges_ι _ _ (sndLeg ⁻¹' F)
    fun f g e ↦ (leg_mem_of_homMk_eq hE hF f g e).2

/-- For nested setups, the induced monomorphism of mapping spaces is a Kan fibration. -/
theorem fibration_mappingSpace_map_of_subset (h : F ⊆ E) (a b : (corr C F) _⦋0⦌) :
    Fibration (mappingSpace.map a b (map (.of_subset h))) := by
  have := quasicategory hE
  exact mappingSpace.fibration_of_range_eq_onEdges _ _ (sndLeg ⁻¹' F)
    (fun f g e ↦ (leg_mem_of_homMk_eq hE hF f g e).2) _
    (range_mappingSpace_map_of_subset hF h a b)

end SSet.corr
