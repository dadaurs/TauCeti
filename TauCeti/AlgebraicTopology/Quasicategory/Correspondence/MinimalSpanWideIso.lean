/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanWideClosure
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Equivalences of diagrams lift through wide inclusions

For an edge class containing all equivalences and closed under composition,
the inclusion of the wide subcategory lifts equivalences of functors
between any two diagrams valued in that subcategory.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

variable {X C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  (h : C.core.obj (op ⦋1⦌) ⊆ E)
  (hc : ∀ t : C _⦋2⦌, C.δ 2 t ∈ E → C.δ 0 t ∈ E → C.δ 1 t ∈ E)
  {p q : X ⟶ (wideSubcategory C E : SSet)}

include h hc

private lemma range_le_wide_homotopy
    (H : Homotopy (p ≫ (wideSubcategory C E).ι) (q ≫ (wideSubcategory C E).ι))
    (he : ((ihomEdgeEquiv _ _).symm H).IsEquivalence) :
    Subcomplex.range H.h ≤ wideSubcategory C E := by
  rw [range_le_wideSubcategory_iff]
  rintro ⟨x, k⟩
  have ht := ((Edge.CompStruct.compId (Edge.mk' x)).tensor
    (Edge.CompStruct.idComp (Edge.mk' k))).map H.h
  have hm := hc ht.simplex
  rw [ht.d₂, ht.d₀, ht.d₁] at hm
  simp only [Edge.map_edge, Edge.tensor_edge, Edge.mk'_edge] at hm
  rw [← const_app_one _ x, ← const_app_one _ k] at hm
  apply hm
  · have hw : Subcomplex.range (lift (𝟙 X) (const (Δ[1].δ 1 k)) ≫ H.h) ≤ wideSubcategory C E := by
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (Δ[1].δ 1 k)
      rw [← hi]
      fin_cases i
      · change Subcomplex.range (ι₀ ≫ H.h) ≤ _
        rw [H.h₀]
        exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
      · change Subcomplex.range (ι₁ ≫ H.h) ≤ _
        rw [H.h₁]
        exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
    exact (range_le_wideSubcategory_iff _).mp hw x
  · have hv : Subcomplex.range (lift (const (X.δ 0 x)) (𝟙 Δ[1]) ≫ H.h) ≤ C.core := by
      rw [range_le_core_iff_isEquivalence_yonedaEquiv]
      have hx := (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mp he (X.δ 0 x)
      rwa [← Edge.isEquivalence_mk'_edge_iff, ihomEdgeEquiv_symm_map_evalAt_edge] at hx
    exact h (hv _ ⟨k, rfl⟩)

/-- An equivalence of diagrams valued in a wide subcategory lifts from
the ambient quasicategory when the class contains all equivalences and
is closed under composition. -/
theorem nonempty_iso_of_wide
    (e : Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (p ≫ (wideSubcategory C E).ι)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (q ≫ (wideSubcategory C E).ι)))) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm q)) := by
  have := wideSubcategory.innerFibration_ι
    (fun x ↦ h ((Edge.edge_mem_core_iff _).2 (Edge.isEquivalence_id x))) hc
  have := quasicategory_of_innerFibration (wideSubcategory C E).ι
  obtain ⟨a, ha⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp e
  let H := ihomEdgeEquiv _ _ a
  have hH : ((ihomEdgeEquiv _ _).symm H).IsEquivalence := by
    unfold H
    rwa [Equiv.symm_apply_apply]
  let f := Subcomplex.lift H.h (range_le_wide_homotopy h hc H hH)
  have hf : f ≫ (wideSubcategory C E).ι = H.h := rfl
  let H' : Homotopy p q := .mk' f
    (by rw [← cancel_mono (wideSubcategory C E).ι, Category.assoc, hf, H.h₀])
    (by rw [← cancel_mono (wideSubcategory C E).ι, Category.assoc, hf, H.h₁])
  refine HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨(ihomEdgeEquiv _ _).symm H', ?_⟩
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  have hx := (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mp hH x
  rw [← Edge.isEquivalence_mk'_edge_iff, ihomEdgeEquiv_symm_map_evalAt_edge] at hx ⊢
  let j := Subcomplex.homOfLE ((le_wideSubcategory_iff C.core).mpr h)
  let w : (C.core : SSet) _⦋1⦌ := ⟨_, (Edge.edge_mem_core_iff _).2 hx⟩
  exact (Edge.isEquivalence_of_kanComplex (Edge.mk' w)).mk'_app j

end SSet
