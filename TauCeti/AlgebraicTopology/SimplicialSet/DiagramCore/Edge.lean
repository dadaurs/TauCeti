/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Sections
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Basic

/-!
# Relative core paths and equality of morphisms

Two edges with fixed endpoints define the same morphism in the homotopy category
exactly when their vertices in the arrow quasicategory are joined by a path in
its core constant over both endpoints. We use the comparison from the right
mapping space to the two-sided mapping space on connected components.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Remark 1.6 and Lemma 1.9.
-/

public section

open CategoryTheory Simplicial MonoidalClosed

universe u

namespace SSet

variable {A B X : SSet.{u}}

/-- A path in the core of the diagram quasicategory from one extension to
another, constant on the prescribed restriction. -/
@[expose]
def HasRelativeCorePath (i : A ⟶ B) (a : A ⟶ X) (v w : B ⟶ X) : Prop :=
  ∃ H : Δ[1] ⟶ ((ihom B).obj X).core,
    stdSimplex.δ 1 ≫ H = diagramCore.vertex v ∧
    stdSimplex.δ 0 ≫ H = diagramCore.vertex w ∧
    H ≫ core.map ((pre i).app X) = stdSimplex.isTerminalObj₀.from _ ≫ diagramCore.vertex a

open diagramCore in
/-- When the space of extensions is Kan, its edges detect paths in the
diagram core with fixed restriction. -/
theorem hasRelativeCorePath_iff_nonempty_edge (i : A ⟶ B) (a : A ⟶ X)
    [(fixedRestriction i a : SSet).KanComplex]
    (x y : (fixedRestriction i a : SSet) _⦋0⦌) :
    HasRelativeCorePath i a (ihomObj₀Equiv B X x.val) (ihomObj₀Equiv B X y.val) ↔
      Nonempty (Edge x y) := by
  let P := fixedRestriction i a
  have hv (z : (P : SSet) _⦋0⦌) :
      vertex (ihomObj₀Equiv B X z.val) ≫ ((ihom B).obj X).core.ι =
        yonedaEquiv.symm z ≫ P.ι := by
    rw [vertex_ι, Equiv.symm_apply_apply, yonedaEquiv_symm_comp]
    rfl
  constructor
  · rintro ⟨H, h₀, h₁, he⟩
    have hr : Subcomplex.range (H ≫ ((ihom B).obj X).core.ι) ≤ P := by
      rw [show P = _ from fixedRestriction_eq_fiber i a, range_le_fiber_iff,
        Category.assoc, ← core.map_ι, ← Category.assoc, he, Category.assoc, vertex_ι,
        yonedaEquiv_symm_zero, comp_const]
    let h := Subcomplex.lift _ hr
    refine ⟨Edge.mk (yonedaEquiv h) ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply,
        ← cancel_mono P.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, h₀, hv]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply,
        ← cancel_mono P.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, h₁, hv]
  · rintro ⟨e⟩
    let q := Subcomplex.lift P.ι (range_le_core_of_kanComplex P.ι)
    refine ⟨yonedaEquiv.symm e.edge ≫ q, ?_, ?_, ?_⟩
    · rw [← cancel_mono ((ihom B).obj X).core.ι, Category.assoc, Category.assoc,
        Subcomplex.lift_ι, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, hv]
    · rw [← cancel_mono ((ihom B).obj X).core.ι, Category.assoc, Category.assoc,
        Subcomplex.lift_ι, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, hv]
    · rw [← cancel_mono ((ihom A).obj X).core.ι, Category.assoc, Category.assoc,
        Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, fixedRestriction.ι_comp_pre,
        comp_const, vertex_ι, yonedaEquiv_symm_zero, comp_const]

namespace HomotopyCategory

variable [X.Quasicategory] {x y : X _⦋0⦌}

/-- Two edges have equal classes precisely when joined by an edge in the two-sided
mapping space. -/
lemma homMk_eq_iff_nonempty_edge_mappingSpace (e f : Edge x y) :
    homMk e = homMk f ↔
      Nonempty (Edge (mappingSpace.obj₀Equiv.symm e) (mappingSpace.obj₀Equiv.symm f)) := by
  have ht (d : Edge x y) :
      (rightMappingSpace.toMappingSpace x y).app _ (rightMappingSpace.obj₀Equiv.symm d) =
        mappingSpace.obj₀Equiv.symm d :=
    mappingSpace.obj₀Equiv.injective (by simp)
  rw [← (rightMappingSpace.π₀Equiv x y).symm.injective.eq_iff,
    rightMappingSpace.π₀Equiv_symm_homMk, rightMappingSpace.π₀Equiv_symm_homMk,
    ← (rightMappingSpace.bijective_mapπ₀_toMappingSpace x y).1.eq_iff,
    mapπ₀_mk, mapπ₀_mk, ht, ht, π₀.mk_eq_mk_iff_nonempty_edge]

/-- Liu–Zheng Remark 1.6. A path of arrows relative to their endpoints
is equivalent to equality of the corresponding morphisms in the homotopy category. -/
theorem homMk_eq_iff_hasRelativeCorePath (e f : Edge x y) :
    homMk e = homMk f ↔ HasRelativeCorePath ∂Δ[1].ι (boundary.descOne x y)
      (yonedaEquiv.symm e.edge) (yonedaEquiv.symm f.edge) := by
  have : (fixedRestriction ∂Δ[1].ι (boundary.descOne x y) : SSet).KanComplex := by
    rw [← mappingSpace_eq_fixedRestriction]
    infer_instance
  have h := hasRelativeCorePath_iff_nonempty_edge ∂Δ[1].ι (boundary.descOne x y)
  rw [← mappingSpace_eq_fixedRestriction] at h
  specialize h (mappingSpace.obj₀Equiv.symm e) (mappingSpace.obj₀Equiv.symm f)
  rw [mappingSpace.obj₀Equiv_symm_apply_coe, mappingSpace.obj₀Equiv_symm_apply_coe,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact (homMk_eq_iff_nonempty_edge_mappingSpace e f).trans h.symm

end HomotopyCategory

end SSet
