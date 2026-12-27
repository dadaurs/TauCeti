/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Final.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Identity
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.SmallModel
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Terminal vertices from small weakly terminal families

Let `E` be a locally small quasicategory with small colimits. If there is a small set `S` of
vertices such that every vertex of `E` has an edge to a member of `S`, then `E` has a terminal
vertex (`SSet.exists_isTerminalVertex_of_weaklyTerminal`). Dually, a locally small quasicategory
with small limits and a small weakly initial family has an initial vertex
(`SSet.exists_isInitialVertex_of_weaklyInitial`).

This is the general form of Freyd's initial object theorem. The colimit of a small diagram in `E`
has an edge to a member of `S`, so the diagram has a cocone with apex in `S`. Hence the inclusion of
the full subcategory `E_S` on `S` is final. Since `E_S` is locally small with a small set of
vertices, there is a categorical equivalence from a small simplicial set to it. Categorical
equivalences are final as well, so the identity diagram of `E` has the same colimit as a small
diagram, and the apex of this colimit is terminal.

## References

* J. Lurie, *Higher Topos Theory*, §5.5.2.
-/

public section

universe w u

open CategoryTheory CartesianMonoidalCategory Simplicial

namespace SSet

/-- Cocones can be pushed forward along an edge starting at their apex. -/
private lemma coslice.exists_π_app_eq_of_edge {E K : SSet.{u}} [E.Quasicategory] {p : K ⟶ E}
    (c : (coslice p) _⦋0⦌) {x s : E _⦋0⦌} (hc : (π p).app _ c = x) (e : E.Edge x s) :
    ∃ c' : (coslice p) _⦋0⦌, (π p).app _ c' = s := by
  subst hc
  obtain ⟨b, hb, hb'⟩ := join.exists_extension_map_id_ι₀ (objEquiv c).val
    (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm e.edge) (by
      rw [Edge.ι₀_snd_yonedaEquiv_symm_edge, ← yonedaEquiv_symm_zero, Equiv.eq_symm_apply, π_app])
  refine ⟨objEquiv.symm ⟨join.map (𝟙 _) ι₁ ≫ b, ?_⟩, ?_⟩
  · rw [join.inl_map_assoc, Category.id_comp, ← (objEquiv c).property, ← hb, join.inl_map_assoc,
      Category.id_comp]
  · rw [π_app, Equiv.apply_symm_apply, join.inr_map_assoc, hb', Edge.ι₁_snd_yonedaEquiv_symm_edge,
      yonedaEquiv_const]

variable (E : SSet.{max w u}) [E.Quasicategory] [IsLocallySmall.{w} E]

/-- **A locally small quasicategory with small colimits and a small weakly terminal family of
vertices has a terminal vertex.** -/
theorem exists_isTerminalVertex_of_weaklyTerminal [HasColimitsOfSize.{w, u} E]
    (S : Set (E _⦋0⦌)) [Small.{w} S] (hS : ∀ x, ∃ s ∈ S, Nonempty (E.Edge x s)) :
    ∃ x, E.IsTerminalVertex x := by
  let F := E.fullEnhancedSubcategory (· ∈ S)
  have hF : IsFinal F.ι := isFinal_fullEnhancedSubcategory_ι.{w} fun K _ p ↦ by
    obtain ⟨c, -⟩ := HasColimitsOfSize.exists_isColimit_of_small.{w, u} p
    obtain ⟨s, hs, ⟨e⟩⟩ := hS ((coslice.π p).app _ c)
    obtain ⟨c', hc'⟩ := coslice.exists_π_app_eq_of_edge c rfl e
    exact ⟨c', hc' ▸ hs⟩
  have : Small.{w} ((F : SSet.{max w u}) _⦋0⦌) :=
    small_of_surjective (α := S) (f := fun x ↦
      ⟨x.val, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 x.property⟩) fun x ↦
        ⟨⟨x.val, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property⟩, rfl⟩
  obtain ⟨K, _, _, hK⟩ := exists_small_isCategoricalEquivalence_ι.{w} (F : SSet.{max w u})
  apply exists_isTerminalVertex_of_isColimit_id
  rw [← coslice.exists_isColimit_iff_of_isFinal hF (r := F.ι) (by simp),
    ← coslice.exists_isColimit_iff_of_isFinal hK.isFinal (r := K.ι ≫ F.ι) (by simp)]
  exact HasColimitsOfSize.exists_isColimit_of_small.{w, u} _

/-- **A locally small quasicategory with small limits and a small weakly initial family of
vertices has an initial vertex.** -/
theorem exists_isInitialVertex_of_weaklyInitial [HasLimitsOfSize.{w, u} E]
    (S : Set (E _⦋0⦌)) [Small.{w} S] (hS : ∀ x, ∃ s ∈ S, Nonempty (E.Edge s x)) :
    ∃ x, E.IsInitialVertex x := by
  have : HasColimitsOfSize.{w, u} E.op := hasColimitsOfSize_op_iff.2 inferInstance
  have : Small.{w} (E.opObjEquiv ⁻¹' S) :=
    small_of_injective (E.opObjEquiv.injective.restrictPreimage S)
  obtain ⟨x, hx⟩ := exists_isTerminalVertex_of_weaklyTerminal.{w, u} E.op
    (E.opObjEquiv ⁻¹' S) fun x ↦ by
      obtain ⟨s, hs, ⟨e⟩⟩ := hS (E.opObjEquiv x)
      exact ⟨E.opObjEquiv.symm s, by simpa using hs, ⟨by simpa using e.op⟩⟩
  exact ⟨E.opObjEquiv x, by rwa [isInitialVertex_iff_isTerminalVertex_op, Equiv.symm_apply_apply]⟩

end SSet
