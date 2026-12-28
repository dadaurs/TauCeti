/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapCoreFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapDetection

/-!
# Functoriality of the core of correspondences

The core construction for correspondences depends only on the core
of the ambient quasicategory. In particular enlarging the geometric
setup gives a strict isomorphism on cores. A morphism of setups
induces a weak equivalence on cores of correspondences exactly when
it does so on the underlying cores.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {X C D B : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory B]
  {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)} {G : Set (B _⦋1⦌)}
  (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) (hG : IsGeometricSetup B G)

/-- A map on ambient cores suffices to act on cores of correspondences. -/
def mapCore (f : (C.core : SSet) ⟶ D.core) :
    ((corr C E).core : SSet) ⟶ (corr D F).core :=
  (coreFamilyEquiv hF _).symm (coreFamilyEquiv hE _ (𝟙 _) ≫ f)

lemma coreFamilyEquiv_mapCore (p : X ⟶ (corr C E).core) (f : (C.core : SSet) ⟶ D.core) :
    coreFamilyEquiv hF X (p ≫ mapCore hE hF f) = coreFamilyEquiv hE X p ≫ f := by
  rw [coreFamilyEquiv_naturality, mapCore, Equiv.apply_symm_apply, ← Category.assoc,
    ← coreFamilyEquiv_naturality, Category.comp_id]

@[simp]
lemma mapCore_id : mapCore hE hE (𝟙 _) = 𝟙 _ := by
  rw [mapCore, Category.comp_id, Equiv.symm_apply_apply]

@[reassoc (attr := simp)]
lemma mapCore_comp (f : (C.core : SSet) ⟶ D.core) (g : (D.core : SSet) ⟶ B.core) :
    mapCore hE hF f ≫ mapCore hF hG g = mapCore hE hG (f ≫ g) := by
  apply (coreFamilyEquiv hG _).injective
  rw [coreFamilyEquiv_mapCore, mapCore, mapCore, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Category.assoc]

lemma mapCore_eq_core_map {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    mapCore hE hF (core.map f) = core.map (map hf) := by
  have h := coreFamilyEquiv_postcomp hE hF (𝟙 _) hf
  rw [Category.id_comp] at h
  exact (Equiv.symm_apply_eq _).mpr h.symm

/-- Isomorphic ambient cores induce isomorphic correspondence cores. -/
def coreIso (e : (C.core : SSet) ≅ (D.core : SSet)) :
    ((corr C E).core : SSet) ≅ ((corr D F).core : SSet) where
  hom := mapCore hE hF e.hom
  inv := mapCore hF hE e.inv
  hom_inv_id := by rw [mapCore_comp, e.hom_inv_id, mapCore_id]
  inv_hom_id := by rw [mapCore_comp, e.inv_hom_id, mapCore_id]

include hE hF in
theorem isIso_core_map {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) [IsIso (core.map f)] :
    IsIso (core.map (map hf)) := by
  rw [← mapCore_eq_core_map hE hF hf]
  exact (coreIso hE hF (asIso (core.map f))).isIso_hom

include hE in
/-- Enlarging the admissible class preserves the core strictly. -/
theorem isIso_core_map_of_subset {E' : Set (C _⦋1⦌)}
    (hE' : IsGeometricSetup C E') (h : E ⊆ E') :
    IsIso (core.map (map (.of_subset h))) := by
  have : IsIso (core.map (𝟙 C)) := by rw [core.map_id]; infer_instance
  exact isIso_core_map hE hE' (.of_subset h)

theorem isWeakHomotopyEquivalence_mapCore_iff (f : (C.core : SSet) ⟶ D.core) :
    IsWeakHomotopyEquivalence (mapCore hE hF f) ↔ IsWeakHomotopyEquivalence f := by
  have := isWeakHomotopyEquivalence_evaluation (coreFamilyEquiv hE)
    (fun g p ↦ coreFamilyEquiv_naturality hE g p)
  rw [isWeakHomotopyEquivalence_iff_of_twisted_family (coreFamilyEquiv hF)
    (fun g p ↦ coreFamilyEquiv_naturality hF g p), mapCore, Equiv.apply_symm_apply]
  exact ⟨fun _ ↦ IsWeakHomotopyEquivalence.of_precomp (coreFamilyEquiv hE _ (𝟙 _)) f,
    fun _ ↦ inferInstance⟩

include hE hF in
theorem isWeakHomotopyEquivalence_core_map_iff {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    IsWeakHomotopyEquivalence (core.map (map hf)) ↔ IsWeakHomotopyEquivalence (core.map f) := by
  rw [← mapCore_eq_core_map hE hF hf, isWeakHomotopyEquivalence_mapCore_iff]

end SSet.corr
