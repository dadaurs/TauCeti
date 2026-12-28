/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Single
public import TauCeti.AlgebraicTopology.Quasicategory.TruncatedEdge
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.TruncatedTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.FiniteLimits

/-!
# Truncated maps of tuples

A functor which preserves pullbacks of the edges in a geometric setup `E` preserves the
`n`-truncated edges in `E` (`SSet.IsGeometricSetupHom.map_mem_truncatedEdges`). It follows that maps
of finite tuples are truncated if their components are truncated
(`SSet.tuple.exists_mem_truncatedEdges_of_mem_edges`): by induction, it suffices to consider tuples
of length one.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.6.15.
* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 3.3.2.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace SSet

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {E : Set (C _⦋1⦌)}
  {F : Set (D _⦋1⦌)} {f : C ⟶ D}

omit [Quasicategory C] [Quasicategory D] in
/-- A functor which preserves pullbacks of the edges in `E` preserves the comparison maps of squares
whose lower horizontal edge lies in `E`. -/
lemma IsGeometricSetupHom.hasComparisonIn (hf : IsGeometricSetupHom E F f)
    (hE : IsGeometricSetup C E) {A : Set (C _⦋1⦌)} (hA : IsBaseChangeStable A)
    {B : Set (D _⦋1⦌)} (hB : IsBaseChangeStable B) (hAB : Set.MapsTo (f.app (op ⦋1⦌)) A B)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : (square.edgeFst σ 1).edge ∈ E) (h : HasComparisonIn A σ) :
    HasComparisonIn B (σ ≫ f) := by
  obtain ⟨τ, hτ, hP⟩ := hE.exists_isPullbackSquare (square.cospan σ) (by
    rwa [square.ι_zero_comp_cospan, ← square.edgeFst_edge])
  have hc := (isPullbackSquare_iff_isLimit hτ).1 hP
  obtain ⟨η⟩ := hc.nonempty_edge (square.cone σ)
  have hτ₁ : (square.edgeFst τ 1).edge ∈ E := by
    rwa [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hτ, square.ι_zero_comp_cospan,
      ← square.edgeFst_edge]
  let m := slice.map (p := square.cospan σ) (𝟙 _) f (Category.id_comp _)
  refine (hasComparisonIn_iff_of_cospan_eq hB (square.cospan_comp σ f)
    (d := m.app _ (square.cone σ))
    (by rw [slice.objEquiv_map_app_coe, square.objEquiv_cone]; simp) (η.map m) ?_).2 ?_
  · rw [slice.isLimit_iff_isLimitCone, slice.objEquiv_map_app_coe, Equiv.apply_symm_apply,
      join.map_id, Category.id_comp, Category.assoc, isLimitCone_coneIso_hom_comp_iff]
    exact hf.isPullbackSquare hP hτ₁
  · have := (hasComparisonIn_iff_of_edge hA η hc).1 h
    have hπ := slice.map_π (p := square.cospan σ) (𝟙 _) f (Category.id_comp _)
    exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hπ _) η.edge)
      (hAB this)

/-- **Truncated edges under a morphism of geometric setups.** A functor which preserves pullbacks
of the edges in `E` preserves the `n`-truncated edges in `E`. -/
theorem IsGeometricSetupHom.map_mem_truncatedEdges (hf : IsGeometricSetupHom E F f)
    (hC : IsGeometricSetup C Set.univ) (hD : IsGeometricSetup D Set.univ)
    (hE : IsGeometricSetup C E) (n : ℕ) {e : C _⦋1⦌} (he : e ∈ E) (h : e ∈ truncatedEdges C n) :
    f.app _ e ∈ truncatedEdges D n := by
  induction n generalizing e with
  | zero =>
    exact (Edge.edge_mem_core_iff ((Edge.mk' e).map f)).2
      (((Edge.edge_mem_core_iff (Edge.mk' e)).1 h).map f)
  | succ n ih =>
    rw [mem_truncatedEdges_succ_iff] at h ⊢
    have hE' : (square.edgeFst (square.diagonal (yonedaEquiv.symm e)) 1).edge ∈ E := by
      refine Set.mem_of_eq_of_mem (square.edgeFst_diagonal_one_edge _) ?_
      rwa [Equiv.apply_symm_apply]
    have hn := (isBaseChangeStable_truncatedEdges (isGeometricSetup_univ_iff.1 hC) n)
    have hEs := hE.toIsBaseChangeStable
    have := hf.hasComparisonIn hE (A := E ∩ truncatedEdges C n) (hEs.inter hn)
      (isBaseChangeStable_truncatedEdges (isGeometricSetup_univ_iff.1 hD) n)
      (fun e he ↦ ih he.1 he.2) hE' (by
        obtain ⟨c, η, hc, h⟩ := h
        exact ⟨c, η, hc, hE.diagonal_mem he hc η, h⟩)
    rwa [← yonedaEquiv_symm_comp, square.diagonal_def, ← Category.assoc, ← square.diagonal_def]

namespace tuple

/-- **Maps of tuples with truncated components are truncated.** -/
theorem exists_mem_truncatedEdges_of_mem_edges (hC : IsGeometricSetup C Set.univ)
    (ht : ∃ x, C.IsTerminalVertex x) (hE : IsGeometricSetup C E)
    (htr : ∀ e ∈ E, ∃ l, e ∈ truncatedEdges C l) {e : (tuple C) _⦋1⦌} (he : e ∈ edges E) :
    ∃ l, e ∈ truncatedEdges (tuple C) l := by
  have hT := isGeometricSetup_univ hC ht
  have hs := isBaseChangeStable_truncatedEdges (isGeometricSetup_univ_iff.1 hT)
  refine edges_induction_single hE (P := fun e ↦ ∃ l, e ∈ truncatedEdges (tuple C) l)
    (fun e h ↦ ⟨0, (Edge.edge_mem_core_iff e).2 h⟩) (fun t _ _ ⟨l, h⟩ ⟨l', h'⟩ ↦ ?_)
    (fun hσ _ ⟨l, h⟩ ↦ ⟨l, (hs l).mem_of_isPullbackSquare hσ h⟩) (fun e he ↦ ?_) he
  · exact ⟨max l l', (hs _).mem_of_compStruct t (truncatedEdges_mono (le_max_left _ _) h)
      (truncatedEdges_mono (le_max_right _ _) h')⟩
  · obtain ⟨l, h⟩ := htr e he
    exact ⟨l, (isGeometricSetupHom_single E).map_mem_truncatedEdges hC hT hE l he h⟩

end tuple

end SSet
