/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Limits and colimits of the identity diagram

The apex of a limit cone over the identity diagram of a quasicategory `S` is an initial vertex
(`SSet.slice.IsLimit.isInitialVertex_π`). Dually, a quasicategory whose identity diagram has a
colimit has a terminal vertex (`SSet.exists_isTerminalVertex_of_isColimit_id`).

A cone `v : Δ[0] ⋆ S ⟶ S` over the identity with apex `s` contracts `S` to `s`, and `s` is initial
as soon as the component `v_s : s ⟶ s` of this contraction is an equivalence. Pasting `v` with
itself gives a map `Δ[0] ⋆ (Δ[0] ⋆ S) ⟶ S`, that is an endomorphism of the cone `v` whose image in
`S` is `v_s`. If `v` is a limit cone, every endomorphism of it is an equivalence, and so is `v_s`.

This is the higher-categorical form of the first step of Freyd's adjoint functor theorem.

## References

* J. Lurie, *Higher Topos Theory*, §5.5.2.
-/

public section

universe u

open CategoryTheory CartesianMonoidalCategory Simplicial

namespace SSet

variable {S : SSet.{u}}

/-- The restriction of the map from the cylinder to the cone to the vertical edge at a vertex. -/
private lemma lift_const_comp_cylinderToCone (s : S _⦋0⦌) :
    lift (const s) (𝟙 Δ[1]) ≫ join.cylinderToCone S =
      (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 _) (const s) := by
  have h : lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫ join.cylinderToCone Δ[0] =
      (join.stdSimplexIso.{u} 0 0).inv := by
    rw [← Iso.comp_hom_eq_id, join.stdSimplexIso_zero_zero_hom, Category.assoc,
      join.cylinderToCone_π, lift_snd]
  rw [← h, Category.assoc, ← join.whiskerRight_cylinderToCone, lift_whiskerRight_assoc,
    comp_const]

namespace slice

variable {c : (slice (𝟙 S)) _⦋0⦌}

/-- The pasting of a cone over the identity with itself. -/
private noncomputable def selfPaste (c : (slice (𝟙 S)) _⦋0⦌) : join Δ[1] S ⟶ S :=
  join.map (join.stdSimplexIso 0 0).inv (𝟙 S) ≫ (join.associator _ _ _).hom ≫
    join.map (𝟙 _) (objEquiv c).val ≫ (objEquiv c).val

private lemma inr_selfPaste (c : (slice (𝟙 S)) _⦋0⦌) : join.inr _ _ ≫ selfPaste c = 𝟙 S := by
  rw [selfPaste, join.inr_map_assoc, Category.id_comp, join.inr_associator_hom_assoc,
    join.inr_map_assoc, reassoc_of% (objEquiv c).property, (objEquiv c).property]

private lemma map_δ_one_selfPaste (c : (slice (𝟙 S)) _⦋0⦌) :
    join.map (stdSimplex.δ 1) (𝟙 S) ≫ selfPaste c = (objEquiv c).val := by
  rw [selfPaste, ← join.map_comp_assoc, join.δ_one_comp_stdSimplexIso_inv, Category.id_comp,
    join.map_inl_id_associator_hom_assoc, ← join.map_comp_assoc, (objEquiv c).property,
    Category.id_comp, join.map_id, Category.id_comp]

private lemma map_δ_zero_selfPaste (c : (slice (𝟙 S)) _⦋0⦌) :
    join.map (stdSimplex.δ 0) (𝟙 S) ≫ selfPaste c = (objEquiv c).val := by
  rw [selfPaste, ← join.map_comp_assoc, join.δ_zero_comp_stdSimplexIso_inv, Category.id_comp,
    ← join.inr_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, join.inr_map_assoc,
    (objEquiv c).property, Category.comp_id]

/-- The endomorphism of a cone over the identity given by its component at the apex. -/
private noncomputable def selfEdge (c : (slice (𝟙 S)) _⦋0⦌) : (slice (𝟙 S)).Edge c c :=
  Edge.mk (yonedaEquiv (homEquiv.symm ⟨selfPaste c, inr_selfPaste c⟩))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv.symm.injective.eq_iff,
        Equiv.symm_apply_apply]
      apply hom_ext
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, map_δ_one_selfPaste, objEquiv_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv.symm.injective.eq_iff,
        Equiv.symm_apply_apply]
      apply hom_ext
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, map_δ_zero_selfPaste, objEquiv_apply])

private lemma π_app_selfEdge (c : (slice (𝟙 S)) _⦋0⦌) :
    (π (𝟙 S)).app _ (selfEdge c).edge =
      yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
        join.map (𝟙 _) (join.inl _ _ ≫ (objEquiv c).val) ≫ (objEquiv c).val) := by
  rw [selfEdge]
  simp only [Edge.mk_edge]
  rw [← yonedaEquiv_comp, comp_π, Equiv.apply_symm_apply]
  dsimp only
  rw [selfPaste, join.inl_map_assoc, join.inl_associator_hom_assoc, ← join.map_comp_assoc,
    Category.id_comp]

/-- **The apex of a limit cone over the identity diagram** of a quasicategory is an initial
vertex. -/
theorem IsLimit.isInitialVertex_π [S.Quasicategory] (hc : IsLimit (𝟙 S) c) :
    S.IsInitialVertex ((π (𝟙 S)).app _ c) := by
  set s := (π (𝟙 S)).app _ c with hs
  have hv : join.inl _ _ ≫ (objEquiv c).val = const s := by
    rw [← yonedaEquiv_symm_zero, Equiv.eq_symm_apply, hs, π_app]
  have h₀ : ι₀ ≫ join.cylinderToCone S ≫ (objEquiv c).val = const s := by
    rw [join.ι₀_cylinderToCone_assoc, hv, comp_const]
  have h₁ : ι₁ ≫ join.cylinderToCone S ≫ (objEquiv c).val = 𝟙 S := by
    rw [join.ι₁_cylinderToCone_assoc, (objEquiv c).property]
  apply isInitialVertex_of_contraction_of_isEquivalence s _ h₀ h₁
  -- The component at `s` is the image of an endomorphism of the terminal vertex `c`.
  obtain ⟨I⟩ := ((isLimit_iff c).1 hc).nonempty_invStruct
    ((isLimit_iff c).1 hc) (selfEdge c)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (I.isEquivalence.map (π (𝟙 S)))
  rw [Edge.map_edge, π_app_selfEdge, Homotopy.component_edge, Homotopy.mk'_h, hv,
    ← Category.assoc (lift _ _), lift_const_comp_cylinderToCone, Category.assoc]

end slice

/-- A quasicategory whose identity diagram has a limit has an initial vertex. -/
theorem exists_isInitialVertex_of_isLimit_id [S.Quasicategory]
    (h : ∃ c, slice.IsLimit (𝟙 S) c) : ∃ x, S.IsInitialVertex x :=
  let ⟨_, hc⟩ := h
  ⟨_, hc.isInitialVertex_π⟩

/-- A quasicategory whose identity diagram has a colimit has a terminal vertex. -/
theorem exists_isTerminalVertex_of_isColimit_id [S.Quasicategory]
    (h : ∃ c, coslice.IsColimit (𝟙 S) c) : ∃ x, S.IsTerminalVertex x := by
  rw [coslice.exists_isColimit_iff_exists_isLimit_op, opFunctor.map_id] at h
  obtain ⟨x, hx⟩ := exists_isInitialVertex_of_isLimit_id (S := S.op) h
  refine ⟨S.opObjEquiv x, (isInitialVertex_op_iff _).1 ?_⟩
  rwa [Equiv.symm_apply_apply]

end SSet
