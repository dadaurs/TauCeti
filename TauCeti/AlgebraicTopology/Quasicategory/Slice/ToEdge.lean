/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg

/-!
# Objects of the slice over an object

An object of the slice `C_{/x}` over an object `x` is an edge `y ⟶ x`. We define this edge
(`SSet.slice.toEdge`), show that every edge to `x` is of this form
(`SSet.slice.exists_toEdge_edge_eq`), and describe it for the functors induced on slices.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet.slice

open HomotopyCategory

variable {C D : SSet.{u}} {x : C _⦋0⦌}

/-- The edge `y ⟶ x` underlying an object of `C_{/x}`. -/
noncomputable def toEdge (v : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌) :
    Edge ((slice.π _).app _ v) x :=
  (leg v (yonedaEquiv (𝟙 Δ[0]))).ofEq rfl (by simp)

lemma toEdge_edge_eq_leg (v : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌) :
    (toEdge v).edge = (leg v (yonedaEquiv (𝟙 Δ[0]))).edge :=
  Edge.ofEq_edge _ rfl (by simp)

lemma toEdge_edge (v : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌) :
    (toEdge v).edge = yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (slice.objEquiv v).val) := by
  rw [toEdge_edge_eq_leg, leg_edge, Equiv.symm_apply_apply, join.map_id, Category.id_comp]

/-- An edge of `C_{/x}` is a triangle over `x`. -/
noncomputable def toEdgeCompStruct {v v' : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌} (a : Edge v v') :
    Edge.CompStruct (a.map (slice.π _)) (toEdge v') (toEdge v) :=
  (legCompStruct a (yonedaEquiv (𝟙 Δ[0]))).ofEq rfl
    (toEdge_edge_eq_leg v').symm (toEdge_edge_eq_leg v).symm

lemma homMk_map_π_comp_homMk_toEdge {v v' : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌} (a : Edge v v') :
    homMk (a.map (slice.π _)) ≫ homMk (toEdge v') = homMk (toEdge v) :=
  homMk_comp_homMk (toEdgeCompStruct a)

/-- The functor induced on slices sends an edge to its image. -/
lemma toEdge_map_app_edge (f : C ⟶ D) {y : D _⦋0⦌} (h : 𝟙 Δ[0] ≫ const x ≫ f = const y)
    (v : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌) :
    (toEdge ((slice.map (𝟙 _) f h).app _ v)).edge = f.app _ (toEdge v).edge := by
  rw [toEdge_edge, toEdge_edge, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp,
    ← Category.assoc, yonedaEquiv_comp]

/-- Every edge to `x` is an object of `C_{/x}`. -/
lemma exists_toEdge_edge_eq {y : C _⦋0⦌} (e : Edge y x) :
    ∃ v : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌, (slice.π _).app _ v = y ∧
      (toEdge v).edge = e.edge := by
  let v : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌ := slice.objEquiv.symm
    ⟨(join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.edge, by
      rw [← Category.assoc, join.inr_comp_stdSimplexIso_zero_zero_hom,
        stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_zero]⟩
  have hv : (toEdge v).edge = e.edge := by
    rw [toEdge_edge, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  exact ⟨v, by rw [← (toEdge v).src_eq, hv, e.src_eq], hv⟩

end SSet.slice
