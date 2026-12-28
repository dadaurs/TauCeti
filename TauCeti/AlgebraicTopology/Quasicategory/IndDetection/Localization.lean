/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Localization
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Generators

/-!
# Small inversion tests for accessible reflections

For functors preserving κ-filtered colimits, inverting the unit on a small
generating family suffices to invert every edge inverted by the reflector.
This test uses preservation at the same cardinal by the right adjoint.

## References

* J. Lurie, *Higher Topos Theory*, §5.5.4.
-/

public section

open CategoryTheory MonoidalClosed SSet Simplicial

universe w u

namespace SSet

variable {C D E : SSet.{u}} [E.Quasicategory]

/-- A functor inverts a marking precisely when it inverts every edge inverted
by the localization at the marking. -/
theorem IsLocalization.invertedEdges_subset_iff [D.Quasicategory] {f : C ⟶ D}
    {W : Set (C _⦋1⦌)} (hf : IsLocalization f W) (g : C ⟶ E) :
    invertedEdges f ⊆ invertedEdges g ↔ W ⊆ invertedEdges g := by
  constructor
  · exact fun h w hw ↦ h (((Edge.mk' w).mem_invertedEdges_iff f).2 (hf.isEquivalence_map w hw))
  · intro h w hw
    obtain ⟨k, α, hα⟩ := hf.exists_factorization_up_to_equivalence g fun v hv ↦
      ((Edge.mk' v).mem_invertedEdges_iff g).1 (h hv)
    apply ((Edge.mk' w).mem_invertedEdges_iff g).2
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    apply (hα.isIso_homotopyCategoryHomMk_map_iff w).1
    have he := ((Edge.mk' w).mem_invertedEdges_iff f).1 hw
    exact (he.map k).isIso_homotopyCategoryHomMk

/-- Postcomposition inverts the components of a transformation on generators
if and only if it inverts all components, provided the two composites preserve
the colimits used in the presentations. -/
theorem GeneratesUnderCardinalFilteredColimits.image_component_subset_invertedEdges_iff
    [C.Quasicategory] {κ : Cardinal.{w}} {S : Set (C _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ) {f g : C ⟶ D} (η : Homotopy f g)
    (L : D ⟶ E) [PreservesCardinalFilteredColimits (f ≫ L) κ]
    [PreservesCardinalFilteredColimits (g ≫ L) κ] :
    (fun x ↦ (η.component x).edge) '' S ⊆ invertedEdges L ↔
      Set.range (fun x ↦ (η.component x).edge) ⊆ invertedEdges L := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Set.image_subset_range _ _).trans h⟩
  have h' := hS.isEquivalence_component (η.postcomp L) (fun x hx ↦ by
    rw [Homotopy.component_postcomp]
    exact ((η.component x).mem_invertedEdges_iff L).1 (h ⟨x, hx, rfl⟩))
  rintro _ ⟨x, rfl⟩
  exact ((η.component x).mem_invertedEdges_iff L).2 (by
    rw [← Homotopy.component_postcomp]
    exact h' x)

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    [SSet.IsFullyFaithful G.hom] {κ : Cardinal.{w}} [PreservesCardinalFilteredColimits G.hom κ]

include adj

/-- For a reflective localization whose right adjoint preserves κ-filtered
colimits, a small generating family gives a small inversion test for functors
preserving κ-filtered colimits, uniform in the target quasicategory. -/
theorem exists_small_invertedEdges_test {S : Set (C.obj _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ) [Small.{w} S] :
    ∃ W : Set (C.obj _⦋1⦌), Small.{w} W ∧ W ⊆ invertedEdges F.hom ∧
      ∀ {E : SSet.{u}} [E.Quasicategory] (L : C.obj ⟶ E) [PreservesCardinalFilteredColimits L κ],
        (invertedEdges F.hom ⊆ invertedEdges L ↔ W ⊆ invertedEdges L) := by
  obtain ⟨η, hη, hloc⟩ := adj.exists_isLocalization_unit
  have hf := hloc _ (Set.Subset.refl _) hη
  have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
  refine ⟨(fun x ↦ (η.component x).edge) '' S, inferInstance,
    (Set.image_subset_range _ _).trans hη, ?_⟩
  intro E _ L _
  exact (hf.invertedEdges_subset_iff L).trans
    (hS.image_component_subset_invertedEdges_iff η L).symm

end CategoryTheory.Bicategory.Adjunction
