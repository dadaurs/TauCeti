/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UpperSection
public import TauCeti.AlgebraicTopology.Quasicategory.Localization
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Localization of the interval shape at horizontal edges

The upper endpoint functor is a localization. Essential surjectivity
of restriction follows by expanding intervals to the left. The section
of the projection reflects equivalences of restricted diagrams. This
also proves localization for the twisted arrows of every standard simplex.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalClosed Opposite

namespace SSet.corr

variable {X Y : SSet.{u}} {n : SimplexCategory}

private lemma isIso_of_degenerate {p : X ⟶ Y} {w : X _⦋1⦌}
    (h : ∃ z : Y _⦋0⦌, p.app _ w = Y.σ 0 z) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' w).map p)) := by
  obtain ⟨z, h⟩ := h
  rw [Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq (e' := Edge.id z)
    (by rw [Edge.map_edge, Edge.mk'_edge, Edge.id_edge, h]), HomotopyCategory.homMk_id]
  infer_instance

lemma upperProjection_isIso (w : (twistedArrow.obj X) _⦋1⦌) (hw : w ∈ horizontalEdges X) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (upperProjection X))) :=
  isIso_of_degenerate (upperProjection_horizontal hw)

/-- Horizontal edges in a single interval shape. -/
def shapeHorizontal (n : SimplexCategory) : Set ((shape.{u}.obj n) _⦋1⦌) :=
  {w | ∃ (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (h : a.toOrderHom 1 ≤ j),
    yonedaEquiv (horizontal a j h) = w}

theorem isLocalization_upper (n : SimplexCategory) :
    IsLocalization (upper.{u} n) (shapeHorizontal n) := by
  apply isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso.mpr
  constructor
  · rintro _ ⟨a, j, h, rfl⟩
    apply isIso_of_degenerate
    rw [← yonedaEquiv_comp, horizontal_upper, ← σ_zero_eq_yonedaEquiv_const]
    exact ⟨_, rfl⟩
  intro C _
  constructor
  · intro f hf
    have h : IsSimplex (C.core.obj (op ⦋1⦌)) f := by
      have e (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (ha : a.toOrderHom 1 ≤ j) :
          (Edge.mk' (yonedaEquiv (horizontal a j ha ≫ f))).IsEquivalence := by
        rw [yonedaEquiv_comp]
        exact (Edge.isEquivalence_iff_of_edge_eq
          (e := Edge.mk' (f.app _ (yonedaEquiv (horizontal a j ha))))
          (e' := (Edge.mk' (yonedaEquiv (horizontal a j ha))).map f) rfl).2
            (hf _ ⟨a, j, ha, rfl⟩)
      refine ⟨fun a j ha ↦ (Edge.edge_mem_core_iff _).2 (e a j ha), ?_⟩
      intro a b hab
      have ht (k : Fin 2) : (square.edgeFst (rect a b hab ≫ f) k).IsEquivalence := by
        rw [← Edge.isEquivalence_mk'_edge_iff, edgeFst_rect]
        exact e _ _ _
      exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (ht 1)).mpr (ht 0)
    refine ⟨upperSection n ≫ f, ?_⟩
    rw [← Category.assoc]
    conv_rhs => rw [← Category.id_comp f]
    exact HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨_, upperSection.isEquivalence n h⟩
  · rintro g g' ⟨e⟩
    have t := (mapHomotopyCategory ((pre (upperSection n)).app C)).mapIso e
    simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
      upperSection_upper_assoc] at t
    exact ⟨t⟩

theorem isLocalization_upperProjection_stdSimplex (n : ℕ) :
    IsLocalization (upperProjection (Δ[n] : SSet.{u})) (horizontalEdges Δ[n]) := by
  have h := (isLocalization_upper.{u} ⦋n⦌).of_iso (twistedArrowIso.symm.app ⦋n⦌)
    (stdSimplex.opIso ⦋n⦌).symm
  have w : twistedArrowIso.hom.app ⦋n⦌ ≫ upper.{u} ⦋n⦌ ≫ (stdSimplex.opIso ⦋n⦌).inv =
      upperProjection Δ[n] := by
    rw [← upperProjection_stdSimplex, Iso.hom_inv_id_app_assoc]
  change IsLocalization (twistedArrowIso.hom.app ⦋n⦌ ≫ upper ⦋n⦌ ≫ (stdSimplex.opIso ⦋n⦌).inv)
    ((twistedArrowIso.inv.app ⦋n⦌).app _ '' shapeHorizontal ⦋n⦌) at h
  rw [w] at h
  refine h.of_subset ?_ upperProjection_isIso
  rintro _ ⟨_, ⟨a, j, ha, rfl⟩, rfl⟩
  refine ⟨⦋n⦌, yonedaEquiv (𝟙 _), a, j, ha, ?_⟩
  unfold spanAnima.run
  erw [Equiv.symm_apply_apply, twistedArrow.map_id, Category.comp_id, yonedaEquiv_comp]

end SSet.corr
