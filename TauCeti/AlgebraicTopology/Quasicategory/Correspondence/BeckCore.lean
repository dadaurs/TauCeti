/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Categorical equivalences on maximal subgroupoids

Restrict invertible transformations to simplicial homotopies of the
induced maps on cores. This allows us to pass from a categorical
comparison of diagram categories to a comparison of their anima.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- An invertible transformation induces a homotopy on cores. -/
theorem nonempty_homotopy_core_map_of_isEquivalence {f g : X ⟶ Y}
    {e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g)}
    (he : e.IsEquivalence) : Nonempty (Homotopy (core.map f) (core.map g)) := by
  let H := ihomEdgeEquiv f g e
  have hv (x : X _⦋0⦌) : Subcomplex.range (lift (const x) (𝟙 Δ[1]) ≫ H.h) ≤ Y.core := by
    rw [range_le_core_iff_isEquivalence_yonedaEquiv]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt e).1 he x)
    have he' : e = (ihomEdgeEquiv _ _).symm H := ((ihomEdgeEquiv _ _).symm_apply_apply e).symm
    rw [he', ihomEdgeEquiv_symm_map_evalAt_edge, Edge.mk'_edge]
  have hc {B D : SSet.{u}} (b : B _⦋0⦌) (d : D _⦋1⦌) :
      B.σ 0 b = (const b).app _ d := by
    rw [σ_zero_eq_yonedaEquiv_const]
    rfl
  have h : Subcomplex.range (X.core.ι ▷ Δ[1] ≫ H.h) ≤ Y.core := by
    rw [range_le_core_iff]
    rintro ⟨x, k⟩
    apply (Edge.isEquivalence_mk'_edge_iff ((Edge.mk'
      ((x.val, k) : (X ⊗ Δ[1]) _⦋1⦌)).map H.h)).2
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    apply Edge.isIso_homotopyCategoryHomMk_map_mk'_tensor
    · rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
        ← Edge.isEquivalence_mk'_edge_iff, Edge.map_edge, Edge.mk'_edge, hc _ x.val]
      exact (Edge.isEquivalence_of_kanComplex (Edge.mk' x)).mk'_app
        (X.core.ι ≫ lift (𝟙 X) (const (Δ[1].δ 1 k)) ≫ H.h)
    · rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
        ← Edge.isEquivalence_mk'_edge_iff, Edge.map_edge, Edge.mk'_edge, hc _ k]
      exact (range_le_core_iff _).1 (hv _) k
  exact ⟨Homotopy.mk' (Subcomplex.lift _ h)
    (by rw [← cancel_mono Y.core.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc,
      H.h₀, core.map_ι])
    (by rw [← cancel_mono Y.core.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc,
      H.h₁, core.map_ι])⟩

namespace QCat

/-- Categorical equivalences induce weak homotopy equivalences on cores. -/
theorem IsCategoricalEquivalence.isWeakHomotopyEquivalence_core_map {A B : QCat.{u}}
    {f : A ⟶ B} (hf : IsCategoricalEquivalence f) :
    IsWeakHomotopyEquivalence (core.map f.hom) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  refine (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).2
    ⟨core.map e.inv.hom, ?_, ?_⟩
  · obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e.unit.symm
    rw [← core.map_comp, ← core.map_id]
    exact nonempty_homotopy_core_map_of_isEquivalence hα
  · obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e.counit
    rw [← core.map_comp, ← core.map_id]
    exact nonempty_homotopy_core_map_of_isEquivalence hα

end QCat

end SSet
