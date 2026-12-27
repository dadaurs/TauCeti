/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.TruncatedEdge
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CartesianTransformation
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Truncated natural transformations

Let `C` be a quasicategory with pullbacks. We show that an edge of `Fun(K, C)` whose components are
`n`-truncated is `n`-truncated.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace SSet

variable {C K : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

omit [Quasicategory C] in
/-- The comparison map may be computed with cones over any diagram equal to the cospan of the
square. -/
lemma hasComparisonIn_iff_of_cospan_eq (hE : IsBaseChangeStable E) {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    {q : (Λ[2, 2] : SSet.{u}) ⟶ C} (h : square.cospan σ = q) {d c : (slice q) _⦋0⦌}
    (hd : (slice.objEquiv d).val = square.coneIso.hom ≫ σ) (η : (slice q).Edge d c)
    (hc : slice.IsLimit _ c) : HasComparisonIn E σ ↔ (η.map (slice.π _)).edge ∈ E := by
  subst h
  obtain rfl : d = square.cone σ :=
    slice.objEquiv.injective (Subtype.ext (hd.trans (square.objEquiv_cone σ).symm))
  exact hasComparisonIn_iff_of_edge hE η hc

/-- If the comparison maps of the values of a square in `Fun(K, C)` belong to `E`, then the
components of its comparison map do. -/
lemma HasComparisonIn.of_forall_evalAt (hC : IsGeometricSetup C Set.univ)
    (hE : IsBaseChangeStable E) {σ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom K).obj C}
    (h : ∀ x, HasComparisonIn E (σ ≫ evalAt x C)) :
    HasComparisonIn {α | ∀ x, (evalAt x C).app _ α ∈ E} σ := by
  obtain ⟨τ, hτ, hP⟩ :=
    (isGeometricSetup_univ_ihom K hC).exists_isPullbackSquare (square.cospan σ) (Set.mem_univ _)
  have hc := (isPullbackSquare_iff_isLimit hτ).1 hP
  obtain ⟨η⟩ := hc.nonempty_edge (square.cone σ)
  refine ⟨_, η, hc, fun x ↦ ?_⟩
  have hx := (slice.isLimit_iff_forall_evalAt (fun x ↦ by
    obtain ⟨τ, hτ, h⟩ := hC.exists_isPullbackSquare (square.cospan σ ≫ evalAt x C) (Set.mem_univ _)
    exact ⟨_, (isPullbackSquare_iff_isLimit hτ).1 h⟩) _).1 hc x
  have key := (hasComparisonIn_iff_of_cospan_eq hE (square.cospan_comp σ (evalAt x C))
    (d := (slice.map (𝟙 _) (evalAt x C) (Category.id_comp _)).app _ (square.cone σ))
    (by rw [slice.objEquiv_map_app_coe, square.objEquiv_cone]; simp)
    (η.map (slice.map (𝟙 _) (evalAt x C) (Category.id_comp _))) hx).1 (h x)
  have hπ := slice.map_π (p := square.cospan σ) (𝟙 _) (evalAt x C) (Category.id_comp _)
  exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hπ _) η.edge).symm key

/-- **A transformation with `n`-truncated components is `n`-truncated.** -/
theorem mem_truncatedEdges_of_forall_evalAt (hC : IsGeometricSetup C Set.univ) (n : ℕ)
    {α : ((ihom K).obj C) _⦋1⦌} (h : ∀ x, (evalAt x C).app _ α ∈ truncatedEdges C n) :
    α ∈ truncatedEdges ((ihom K).obj C) n := by
  induction n generalizing α with
  | zero =>
    refine (Edge.edge_mem_core_iff (Edge.mk' α)).2
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_)
    exact (Edge.edge_mem_core_iff ((Edge.mk' α).map (evalAt x C))).1 (h x)
  | succ n ih =>
    rw [mem_truncatedEdges_succ_iff]
    refine (HasComparisonIn.of_forall_evalAt hC
      (isBaseChangeStable_truncatedEdges (isGeometricSetup_univ_iff.1 hC) n) fun x ↦ ?_).mono
      fun _ ↦ ih
    have := h x
    rwa [mem_truncatedEdges_succ_iff, ← yonedaEquiv_symm_comp, square.diagonal_def,
      ← Category.assoc, ← square.diagonal_def] at this

end SSet
