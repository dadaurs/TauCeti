/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory

/-!
# Wide subcategories determined by a composition-closed class

The inclusion of the simplices all of whose edges belong to a given
class is an inner fibration as soon as the class contains identities
and is closed under composition. This applies to the covariant class
of correspondences without requiring a geometric setup on Corr itself.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.wideSubcategory

variable {C : SSet.{u}} {W : Set (C _⦋1⦌)}
  (hId : ∀ x : C _⦋0⦌, (Edge.id x).edge ∈ W)

include hId

private lemma constant_mem {n : SimplexCategory} (i : Fin (n.len + 1)) (s : C.obj (op n)) :
    C.map (SimplexCategory.const ⦋1⦌ n i).op s ∈ W := by
  have h := hId (C.map (SimplexCategory.const ⦋0⦌ n i).op s)
  rw [Edge.id_edge, SimplicialObject.σ_def, ← Functor.map_comp_apply, ← op_comp] at h
  exact h

lemma obj_one_eq : (wideSubcategory C W).obj (op ⦋1⦌) = W := by
  refine Set.Subset.antisymm ((le_wideSubcategory_iff _).mp le_rfl) ?_
  intro s hs a
  obtain ⟨i, rfl⟩ | rfl := SimplexCategory.eq_of_one_to_one a
  · exact constant_mem hId i s
  · simpa

variable (hc : ∀ t : C _⦋2⦌, C.δ 2 t ∈ W → C.δ 0 t ∈ W → C.δ 1 t ∈ W)
include hc

lemma mem_two_iff (t : C _⦋2⦌) :
    t ∈ (wideSubcategory C W).obj (op ⦋2⦌) ↔ C.δ 2 t ∈ W ∧ C.δ 0 t ∈ W := by
  refine ⟨fun h ↦ ⟨h (SimplexCategory.δ 2), h (SimplexCategory.δ 0)⟩, ?_⟩
  rintro ⟨ha, hb⟩ a
  obtain rfl | rfl | rfl | ⟨i, rfl⟩ := SimplexCategory.eq_of_one_to_two' a
  · exact hb
  · exact hc t ha hb
  · exact ha
  · exact constant_mem hId i t

/-- Closure under identities and composition suffices for the inclusion
of the wide subcategory to lift all inner horns. -/
theorem innerFibration_ι : InnerFibration (wideSubcategory C W).ι where
  mem := by
    rintro _ _ _ ⟨i, h0, hn⟩
    constructor
    intro a b sq
    have hb : Subcomplex.range b ≤ wideSubcategory C W := by
      rename_i n
      obtain _ | n := n
      · obtain rfl : i = 1 := by
          rw [Fin.lt_def] at h0 hn
          ext
          simp at h0 hn ⊢
          lia
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, mem_two_iff hId hc]
        have h (i : Fin 3) (hi : i ≠ 1) : C.δ i (yonedaEquiv b) ∈ W := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 i hi, Category.assoc, ← sq.w,
            ← Category.assoc, yonedaEquiv_comp]
          exact (le_wideSubcategory_iff _).mp le_rfl (yonedaEquiv (horn.ι 1 i hi ≫ a)).property
        exact ⟨h 2 (by decide), h 0 (by decide)⟩
      · apply (range_le_wideSubcategory_iff _).mpr
        intro y
        have hy : y ∈ Λ[_, i].obj (op ⦋1⦌) := horn_obj_eq_univ i 1 (by lia) ▸ Set.mem_univ y
        have h : b.app _ y = (a.app _ ⟨y, hy⟩).val := congr($(sq.w).app _ ⟨y, hy⟩).symm
        rw [h]
        exact (le_wideSubcategory_iff _).mp le_rfl (a.app _ ⟨y, hy⟩).property
    exact ⟨⟨{ l := Subcomplex.lift b hb
              fac_left := by rw [← cancel_mono (Subcomplex.ι _)]; simp [sq.w] }⟩⟩

end SSet.wideSubcategory
