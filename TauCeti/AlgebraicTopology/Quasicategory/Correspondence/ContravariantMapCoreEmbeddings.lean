/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapCoreFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapDetection
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanCovariant

/-!
# The two embeddings on maximal subgroupoids

Both the functor from the opposite and the functor from the admissible
subcategory induce weak equivalences on cores. Under the twisted-arrow
presentation these are the projections to the two endpoints.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {X Y C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- A simplicial inclusion containing the core of a quasicategory
induces an isomorphism on maximal subgroupoids. -/
lemma isIso_core_map_of_le_range (f : X ⟶ C) [Mono f] (h : C.core ≤ Subcomplex.range f) :
    IsIso (core.map f) := by
  obtain ⟨g, hg⟩ := (Subcomplex.exists_comp_eq_iff_range_le C.core.ι f).mpr
    ((Subfunctor.range_ι _).le.trans h)
  refine ⟨(coreHomEquiv _ _).symm g, ?_, ?_⟩
  · rw [← cancel_mono X.core.ι, Category.assoc, coreHomEquiv_symm_apply_ι,
      ← cancel_mono f, Category.assoc, hg, core.map_ι, Category.id_comp]
  · rw [← cancel_mono C.core.ι, Category.assoc, core.map_ι, coreHomEquiv_symm_apply_ι_assoc,
      hg, Category.id_comp]

namespace corr

variable (hE : IsGeometricSetup C E)

lemma twistedArrowOpIso_naturality (f : X ⟶ Y) :
    twistedArrow.map (opFunctor.map f) ≫ (twistedArrowOpIso Y).hom =
      (twistedArrowOpIso X).hom ≫ twistedArrow.map f := rfl

lemma coreFamilyEquiv_contravariant :
    coreFamilyEquiv hE _ ((core.opIso C).hom ≫ core.map (contravariant hE)) =
      (twistedArrowOpIso (C.core : SSet)).hom ≫ twistedArrowProjection.app (C.core : SSet) := by
  rw [← cancel_mono C.core.ι, coreFamilyEquiv_apply_ι, Category.assoc, core.map_ι,
    core.opIso_hom_ι_assoc, toTwistedArrow_precomp, toTwistedArrow_contravariant,
    ← Category.assoc, twistedArrowOpIso_naturality, Category.assoc, Category.assoc]
  exact congrArg ((twistedArrowOpIso (C.core : SSet)).hom ≫ ·)
    (twistedArrowProjection.naturality C.core.ι)

lemma coreFamilyEquiv_covariant :
    coreFamilyEquiv hE _ (core.map (covariant E)) =
      twistedArrowProjection.app (wideSubcategory C E : SSet).core ≫
        core.map (wideSubcategory C E).ι := by
  rw [← cancel_mono C.core.ι, coreFamilyEquiv_apply_ι, core.map_ι, toTwistedArrow_precomp,
    toTwistedArrow_covariant, Category.assoc, core.map_ι, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (wideSubcategory C E).ι)
    (twistedArrowProjection.naturality (wideSubcategory C E : SSet).core.ι)

theorem isWeakHomotopyEquivalence_core_map_contravariant :
    IsWeakHomotopyEquivalence (core.map (contravariant hE)) := by
  have : IsWeakHomotopyEquivalence ((core.opIso C).hom ≫ core.map (contravariant hE)) := by
    rw [isWeakHomotopyEquivalence_iff_of_twisted_family (coreFamilyEquiv hE)
      (fun g p ↦ coreFamilyEquiv_naturality hE g p), coreFamilyEquiv_contravariant]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_precomp (core.opIso C).hom _

include hE in
theorem isWeakHomotopyEquivalence_core_map_covariant :
    IsWeakHomotopyEquivalence (core.map (covariant E)) := by
  have := isIso_core_map_of_le_range (wideSubcategory C E).ι
    (((le_wideSubcategory_iff C.core).mpr hE.core_obj_subset).trans (Subfunctor.range_ι _).ge)
  rw [isWeakHomotopyEquivalence_iff_of_twisted_family (coreFamilyEquiv hE)
    (fun g p ↦ coreFamilyEquiv_naturality hE g p), coreFamilyEquiv_covariant]
  infer_instance

end corr

end SSet
