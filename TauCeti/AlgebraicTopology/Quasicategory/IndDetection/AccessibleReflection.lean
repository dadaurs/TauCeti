/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.LocalFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.ColimitPreservation
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors

/-!
# Small presentations of accessible reflections on functor quasicategories

For a κ-accessible source and a reflection whose right adjoint preserves
κ-filtered colimits, a small family of edges presents the reflector against
functors preserving κ-filtered colimits. If the source is cocomplete, this
also holds for the functor quasicategories of small-colimit-preserving functors.
Both equivalences are induced by precomposition with the reflector.

## References

* J. Lurie, *Higher Topos Theory*, §5.5.4.
-/

public section

open CategoryTheory MonoidalClosed SSet Simplicial SimplicialCategory

universe w u

namespace SSet

/-- Functors preserving κ-filtered colimits form a replete full subcategory. -/
theorem isClosedUnderEquivalences_preservesCardinalFilteredColimits
    (C E : SSet.{u}) [E.Quasicategory] (κ : Cardinal.{w}) :
    IsClosedUnderEquivalences (X := (ihom C).obj E) (fun x ↦
      PreservesCardinalFilteredColimits (ihomObj₀Equiv C E x) κ) := by
  rw [isClosedUnderEquivalences_iff]
  intro x y e he
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv C E).symm.surjective x
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv C E).symm.surjective y
  simp only [Equiv.apply_symm_apply]
  refine (preservesCardinalFilteredColimits_iff_of_pointwiseEquivalence
    (ihomEdgeEquiv f g e) (fun c ↦ ?_) κ).1
  rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff,
    Equiv.symm_apply_apply]
  exact he.map _

end SSet

namespace CategoryTheory.Bicategory.Adjunction

/-- A small family of inverted edges presents a reflective localization on
the full functor quasicategories of κ-filtered-colimit-preserving functors.
The same marking works for every target. -/
theorem exists_small_precomp_preservesCardinalFilteredColimits
    {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    [SSet.IsFullyFaithful G.hom] (κ : Cardinal.{w}) [IsCardinalAccessible C.obj κ]
    [PreservesCardinalFilteredColimits G.hom κ] :
    ∃ W : Set (C.obj _⦋1⦌), Small.{w} W ∧ W ⊆ invertedEdges F.hom ∧
      ∀ (E : SSet.{u}) [E.Quasicategory],
        let A := ((ihom D.obj).obj E).fullEnhancedSubcategory fun x ↦
          PreservesCardinalFilteredColimits (ihomObj₀Equiv D.obj E x) κ
        let B := ((ihom C.obj).obj E).fullEnhancedSubcategory fun x ↦
          PreservesCardinalFilteredColimits (ihomObj₀Equiv C.obj E x) κ ∧
            W ⊆ invertedEdges (ihomObj₀Equiv C.obj E x)
        ∃ Φ : (A : SSet) ⟶ (B : SSet), Φ ≫ B.ι = A.ι ≫ (pre F.hom).app E ∧
          QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
            (ObjectProperty.homMk Φ) := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  obtain ⟨_, _, _, hS⟩ := IsCardinalAccessible.exists_generators (C := C.obj) (κ := κ)
  obtain ⟨W, hw, hf, h⟩ := adj.exists_small_invertedEdges_test hS
  refine ⟨W, hw, hf, fun E _ ↦ ?_⟩
  refine adj.isLocalization_of_isFullyFaithful_right.exists_precomp_of_property
    (isClosedUnderEquivalences_preservesCardinalFilteredColimits C.obj E κ)
    (fun x ↦ ?_) fun x _ ↦ h (ihomObj₀Equiv C.obj E x)
  obtain ⟨L, rfl⟩ := (ihomObj₀Equiv D.obj E).symm.surjective x
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (adj.preservesCardinalFilteredColimits_comp_reflector_iff L κ).symm

/-- A small family of inverted edges presents the reflector against
small-colimit-preserving functors, including all higher transformations. -/
theorem exists_small_precomp_presentableLeftFunctors
    {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    [SSet.IsFullyFaithful G.hom] (κ : Cardinal.{w}) [IsCardinalAccessible C.obj κ]
    [PreservesCardinalFilteredColimits G.hom κ] [HasColimitsOfSize.{w, u} C.obj] :
    ∃ W : Set (C.obj _⦋1⦌), Small.{w} W ∧ W ⊆ invertedEdges F.hom ∧
      ∀ E : QCat.{max w u},
        let A := presentableLeftFunctors.{w} D E
        let B := ((ihom C.obj).obj E.obj).fullEnhancedSubcategory fun x ↦
          QCat.preservesSmallColimits.{w} ((homEquiv' C E).symm x) ∧
            W ⊆ invertedEdges (ihomObj₀Equiv C.obj E.obj x)
        ∃ Φ : (A : SSet) ⟶ (B : SSet), Φ ≫ B.ι = A.ι ≫ (pre F.hom).app E.obj ∧
          QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
            (ObjectProperty.homMk Φ) := by
  obtain ⟨_, _, _, hS⟩ := IsCardinalAccessible.exists_generators (C := C.obj) (κ := κ)
  obtain ⟨W, hw, hf, h⟩ := adj.exists_small_invertedEdges_test hS
  refine ⟨W, hw, hf, fun E ↦ ?_⟩
  refine adj.isLocalization_of_isFullyFaithful_right.exists_precomp_of_property
    (Q := fun x ↦ QCat.preservesSmallColimits.{w} ((homEquiv' D E).symm x))
    (QCat.isClosedUnderEquivalences_preservesSmallColimits.{w, u} C E) (fun x ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨L, rfl⟩ := (homEquiv' D E).surjective x
    let K : C ⟶ E := ⟨F.hom ≫ L.hom⟩
    have he : ((pre F.hom).app E.obj).app _ (homEquiv' D E L) = homEquiv' C E K := by
      rw [QCat.homEquiv'_eq, QCat.homEquiv'_eq, pre_app_app_ihomObj₀Equiv_symm]
    rw [he, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      QCat.preservesSmallColimits_iff.{w, u}, QCat.preservesSmallColimits_iff.{w, u}]
    exact (adj.preservesColimitsOfSize_comp_reflector_iff L.hom).symm
  · obtain ⟨L, rfl⟩ := (homEquiv' C E).surjective x
    rw [Equiv.symm_apply_apply] at hx
    rw [QCat.homEquiv'_eq, Equiv.apply_symm_apply]
    have : PreservesCardinalFilteredColimits L.hom κ :=
      ⟨fun _ _ _ _ _ h _ hc ↦ hx h hc⟩
    exact h L.hom

end CategoryTheory.Bicategory.Adjunction
