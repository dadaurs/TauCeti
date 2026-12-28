/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapComparison
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapDetection

/-!
# Homotopy comparison on the mapping spaces of correspondences

The projections to a Kan complex K and its opposite exhibit a weak
equivalence between them. With this identification the map on mapping
spaces induced by the contravariant functor is simplicially homotopic to
inserting an identity right leg and using the span comparison.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Opposite

namespace SSet

variable {X Y C K : SSet.{u}}

lemma Homotopy.isWeakHomotopyEquivalence_iff {f g : X ⟶ Y} (H : Homotopy f g) :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence g := by
  have h (Z : SSet.{u}) : mapπ₀ ((pre f).app Z) = mapπ₀ ((pre g).app Z) := by
    funext z
    obtain ⟨p, rfl⟩ := π₀_mk_ihomObj₀Equiv_symm_surjective Y Z z
    rw [mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm, mapπ₀_pre_app_π₀_mk_ihomObj₀Equiv_symm]
    exact (H.postcomp p).π₀_mk_ihomObj₀Equiv_symm_eq
  constructor
  · intro hf
    exact ⟨fun Z _ ↦ by rw [← h]; exact hf.bijective_mapπ₀_pre_app Z⟩
  · intro hg
    exact ⟨fun Z _ ↦ by rw [h]; exact hg.bijective_mapπ₀_pre_app Z⟩

namespace corr

/-- The two endpoint projections induce an equivalence from a Kan complex
to its opposite, compatible with the twisted-arrow parameter. -/
theorem exists_upperComparison (K : SSet.{u}) [KanComplex K] :
    ∃ r : K ⟶ K.op, IsWeakHomotopyEquivalence r ∧
      Nonempty (Homotopy (twistedArrowProjection.app K ≫ r) (upperProjection K)) := by
  obtain ⟨r, ⟨H⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy
    (twistedArrowProjection.app K) (upperProjection K)
  have := H.isWeakHomotopyEquivalence_iff.mpr inferInstance
  exact ⟨r, IsWeakHomotopyEquivalence.of_precomp (twistedArrowProjection.app K) r, ⟨H⟩⟩

namespace spanAnima

variable [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- The span comparison inverts the family correspondence up to simplicial
homotopy, after pulling back to the twisted parameter. -/
theorem nonempty_homotopy_comparison (hE : IsGeometricSetup C E) (x y : (corr C E) _⦋0⦌)
    (g : K ⟶ (corr C E).mappingSpace x y) :
    Nonempty (Homotopy (twistedArrowProjection.app K ≫ g)
      (homEquiv x y hE K g ≫ comparison x y hE)) := by
  let M : SSet := (corr C E).mappingSpace x y
  let p := comparison x y hE
  let u := homEquiv x y hE M (𝟙 M)
  have := quasicategory hE
  have hp := (twistedArrow_weakEquivalence_iff p).2
    (isWeakHomotopyEquivalence_comparison hE x y)
  have hu : twistedArrow.map p ≫ u = twistedArrowProjection.app _ := by
    unfold u
    rw [← homEquiv_naturality, Category.comp_id]
    exact (homEquiv x y hE _).apply_symm_apply _
  have h : Nonempty (Homotopy (twistedArrowProjection.app M) (u ≫ p)) := by
    have : KanComplex ((𝟭 SSet).obj M) := show KanComplex M from inferInstance
    apply IsWeakHomotopyEquivalence.nonempty_homotopy (twistedArrow.map p)
    rw [← Category.assoc, hu]
    exact ⟨.ofEq (congrArg RelativeMorphism.botEquiv.symm
      (twistedArrowProjection.naturality p))⟩
  obtain ⟨H⟩ := h
  have hg := H.precomp (twistedArrow.map g)
  have e : twistedArrow.map g ≫ u = homEquiv x y hE K g := by
    unfold u
    rw [← homEquiv_naturality, Category.comp_id]
  erw [twistedArrowProjection.naturality, Functor.id_map, ← Category.assoc, e] at hg
  exact ⟨hg⟩

/-- On actual two-sided mapping spaces, the contravariant map agrees up to
simplicial homotopy with reversal followed by inserting the identity leg. -/
theorem exists_contravariant_comparison (x y : C.op _⦋0⦌) :
    ∃ r : (C.op.mappingSpace x y : SSet) ⟶ C.mappingSpace (opObjEquiv y) (opObjEquiv x),
      IsWeakHomotopyEquivalence r ∧
      Nonempty (Homotopy (mappingSpace.map x y (contravariant isGeometricSetup_core))
        (r ≫ inclusion _ _ ≫
          (changeEndpoints _ (obj_contravariant isGeometricSetup_core x).symm
            (obj_contravariant isGeometricSetup_core y).symm).hom ≫
          comparison _ _ isGeometricSetup_core)) := by
  have := quasicategory (isGeometricSetup_core (C := C))
  let M : SSet := C.op.mappingSpace x y
  obtain ⟨r, hr, ⟨H⟩⟩ := exists_upperComparison M
  refine ⟨r ≫ (mappingSpace.reversalIso x y).hom, inferInstance, ?_⟩
  apply IsWeakHomotopyEquivalence.nonempty_homotopy (twistedArrowProjection.app M)
  obtain ⟨G⟩ := nonempty_homotopy_comparison isGeometricSetup_core _ _
    (mappingSpace.map x y (contravariant isGeometricSetup_core))
  rw [homEquiv_contravariant, Category.assoc, Category.assoc, Category.assoc] at G
  rw [← Category.assoc (twistedArrowProjection.app M), Category.assoc,
    Category.assoc r, ← Category.assoc (twistedArrowProjection.app M)]
  obtain ⟨H'⟩ := H.nonempty_symm
  exact G.nonempty_trans (H'.postcomp _)

end spanAnima

end corr

end SSet
