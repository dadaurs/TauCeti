/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CovariantDescent
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanWideIso
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapCore

/-!
# The covariant arrows inside correspondences

For an arbitrary geometric setup, the wide subcategory of admissible
arrows is equivalent to the wide subcategory of correspondences with
invertible left leg. The inverse descends the universal diagram of this
wide subcategory along the lower endpoint projection.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalClosed Opposite

namespace SSet.corr

variable {X C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

lemma core_subset_fstLeg (hE : IsGeometricSetup C E) :
    (corr C E).core.obj (op ⦋1⦌) ⊆ fstLeg ⁻¹' C.core.obj (op ⦋1⦌) := by
  intro w hw
  exact (Edge.edge_mem_core_iff _).mpr
    (((isEquivalence_iff_legs hE w).mp ((Edge.edge_mem_core_iff _).mp hw)).1)

theorem exists_iso_covariantLift (hE : IsGeometricSetup C E)
    (p : X ⟶ ((leftLegSubcategory C E (C.core.obj (op ⦋1⦌))) : SSet)) :
    ∃ v : X ⟶ (wideSubcategory C E : SSet), Nonempty
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (v ≫ covariantLift E)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p)) := by
  have := quasicategory hE
  let ι := (leftLegSubcategory C E (C.core.obj (op ⦋1⦌))).ι
  have hp (w : X _⦋1⦌) : (Edge.mk' (fstLeg ((p ≫ ι).app _ w))).IsEquivalence := by
    apply (Edge.edge_mem_core_iff _).mp
    have hw := (leftLegSubcategory_obj_one (E := E) (C := C) isGeometricSetup_core).le
      (p.app _ w).property
    exact hw
  obtain ⟨v, hv⟩ := exists_iso_covariant_of_fstLeg hE (p ≫ ι) hp
  refine ⟨v, nonempty_iso_of_wide (core_subset_fstLeg hE)
    (fstLeg_mem_of_comp isGeometricSetup_core) ?_⟩
  exact hv

theorem nonempty_iso_of_covariantLift (hE : IsGeometricSetup C E)
    {p q : X ⟶ (wideSubcategory C E : SSet)}
    (h : Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (p ≫ covariantLift E)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (q ≫ covariantLift E)))) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm q)) := by
  apply nonempty_iso_of_wide hE.core_obj_subset (fun _ ↦ hE.mem_of_δ_two_of_δ_zero)
  apply (nonempty_iso_covariant_iff hE p q).mp
  obtain ⟨i⟩ := h
  have j :=
    (mapHomotopyCategory ((ihom X).map (leftLegSubcategory C E (C.core.obj (op ⦋1⦌))).ι)).mapIso i
  let ι := (leftLegSubcategory C E (C.core.obj (op ⦋1⦌))).ι
  have hm (f : X ⟶ _) : ((ihom X).map ι).app _ ((ihomObj₀Equiv _ _).symm f) =
      (ihomObj₀Equiv _ _).symm (f ≫ ι) := (Equiv.eq_symm_apply _).mpr (by simp)
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, hm, hm,
    Category.assoc, Category.assoc] at j
  exact ⟨j⟩

/-- The covariant functor identifies admissible arrows with correspondences
whose left leg is an equivalence. -/
theorem isCategoricalEquivalence_covariantLift (hE : IsGeometricSetup C E) :
    QCat.IsCategoricalEquivalence
      (X := ⟨(wideSubcategory C E : SSet), hE.quasicategory_wideSubcategory⟩)
      (Y := ⟨(leftLegSubcategory C E (C.core.obj (op ⦋1⦌)) : SSet),
        quasicategory_leftLegSubcategory hE isGeometricSetup_core⟩)
      (ObjectProperty.homMk (covariantLift E)) := by
  have := hE.quasicategory_wideSubcategory
  have := quasicategory_leftLegSubcategory hE isGeometricSetup_core
  let Y : SSet := leftLegSubcategory C E (C.core.obj (op ⦋1⦌))
  obtain ⟨v, ⟨i⟩⟩ := exists_iso_covariantLift hE (𝟙 Y)
  have j := (mapHomotopyCategory ((pre (covariantLift E)).app Y)).mapIso i
  have h : Nonempty
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (covariantLift E ≫ v)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (𝟙 (wideSubcategory C E : SSet)))) := by
    apply nonempty_iso_of_covariantLift hE
    simpa [Y] using Nonempty.intro j
  obtain ⟨α, hα⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp h
  obtain ⟨β, hβ⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp ⟨i⟩
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp
    (ObjectProperty.homMk v) (α := α) hα (β := β) hβ

end SSet.corr
